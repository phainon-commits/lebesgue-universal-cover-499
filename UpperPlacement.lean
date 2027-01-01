module

public import LebesgueCover.ConstantWidth
public import Mathlib.Topology.EMetricSpace.Diam

/-!
# Common placement for the 218 support extension

A reduction with explicit geometric premises. The 22 new prices are the first
integer column of the G extension, for i = 179,...,200. Two rational points
suffice for all 44 interpolation inequalities. This module proves the discrete
inequalities, their geometric interpretation, the logic of common placement
and the reduction to the infimum over arbitrary sets of extended diameter ≤ 1.

The two endpoint tests, the geometric placement input, outward rounding of the
retained rows and the volume bound are arguments of the final theorem.
-/

@[expose] public section

open MeasureTheory C13b
open scoped ENNReal

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace UpperPlacement

structure Facet where
  n : Plane
  h : ℝ

def Facet.holds (p : Facet) (K : Set Plane) : Prop := supportFn K p.n ≤ p.h

def Facet.admits (p : Facet) (z : Plane) : Prop := dot2 p.n z ≤ p.h

theorem holds_iff {K : Set Plane} (hK : IsOrbiform K) (p : Facet) :
    p.holds K ↔ ∀ z ∈ K, p.admits z :=
  hK.supportFn_le_iff p.n p.h

/-- Any two supports of the same set can be combined with nonnegative weights. -/
theorem support_mix {K : Set Plane} (hK : IsOrbiform K)
    {q v : Facet} (hq : q.holds K) (hv : v.holds K)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    supportFn K (a • q.n + b • v.n) ≤ a * q.h + b * v.h := by
  refine (hK.supportFn_add_le _ _).trans ?_
  rw [hK.supportFn_smul ha, hK.supportFn_smul hb]
  exact add_le_add (mul_le_mul_of_nonneg_left hq ha) (mul_le_mul_of_nonneg_left hv hb)

/-- The same principle in determinant form. Zero weight on either side is legal. -/
theorem support_between {K : Set Plane} (hK : IsOrbiform K)
    {q v u : Facet} (hq : q.holds K) (hv : v.holds K)
    (hd : 0 < cross2 v.n q.n)
    (ha : 0 ≤ cross2 v.n u.n) (hb : 0 ≤ cross2 u.n q.n)
    (hoff : cross2 v.n u.n * q.h + cross2 u.n q.n * v.h ≤ cross2 v.n q.n * u.h) :
    u.holds K := by
  have hid : cross2 v.n q.n • u.n = cross2 v.n u.n • q.n + cross2 u.n q.n • v.n := by
    apply Complex.ext <;>
      simp only [Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im,
        smul_eq_mul, cross2_apply] <;> ring
  change supportFn K u.n ≤ u.h
  apply le_of_mul_le_mul_left _ hd
  rw [← hK.supportFn_smul hd.le, hid]
  exact (support_mix hK hq hv ha hb).trans hoff

/-- A rational comparison point can replace the exact intersection: each
of the two known right hand sides is bounded by its projection there. -/
theorem support_apex {K : Set Plane} (hK : IsOrbiform K)
    {q v u : Facet} (hq : q.holds K) (hv : v.holds K)
    (hd : 0 < cross2 v.n q.n)
    (ha : 0 ≤ cross2 v.n u.n) (hb : 0 ≤ cross2 u.n q.n)
    {X : Plane} (hqx : q.h ≤ dot2 q.n X) (hvx : v.h ≤ dot2 v.n X)
    (hux : dot2 u.n X ≤ u.h) : u.holds K := by
  apply support_between hK hq hv hd ha hb
  calc
    _ ≤ cross2 v.n u.n * dot2 q.n X + cross2 u.n q.n * dot2 v.n X :=
      add_le_add (mul_le_mul_of_nonneg_left hqx ha) (mul_le_mul_of_nonneg_left hvx hb)
    _ = cross2 v.n q.n * dot2 u.n X := by simp only [cross2_apply, dot2_apply]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hux hd.le

/-! ## Two exact integer tests per G direction -/

/-- Z_i in units 1/10^8, in the order of the 218 price certificate. -/
def prices : List ℕ :=
  [761505, 770133, 778795, 787452, 796104, 804753, 813397, 822036,
   830671, 839302, 847928, 856550, 865167, 873780, 882388, 890993,
   899592, 908187, 916778, 925364, 933946, 942524]

def price (i : Fin 22) : ℕ := prices[i.val]'(by exact i.isLt)

def index (i : Fin 22) : ℕ := 179 + i.val

noncomputable def ell (i : Fin 22) : ℝ := (index i : ℝ) / 2000

noncomputable def loss (i : Fin 22) : ℝ := (price i : ℝ) / 100000000

noncomputable def co (x : ℝ) : ℝ := Real.sqrt (1 - x ^ 2)

/-- Squared, cleared inequality for a comparison point with coordinates
(s,t)/10^8. The first comparison checks the sign before squaring. -/
def vertexTest (s t i z : ℕ) : Bool :=
  decide (i * (t + z) ≤ 2000 * 100000000 ∧
    2000 ^ 2 * s ^ 2 + 2 * (2000 * 100000000) * (i * (t + z)) ≤
      (2000 * 100000000) ^ 2 + (i * (t + z)) ^ 2 + i ^ 2 * s ^ 2)

theorem vertexTests : ∀ i : Fin 22,
    vertexTest 99661410 7420280 (index i) (price i) = true ∧
    vertexTest 99674199 7311478 (index i) (price i) = true := by
  decide +kernel

theorem ell_bounds (i : Fin 22) : 0.0895 ≤ ell i ∧ ell i ≤ 0.1 := by
  have hi : i.val ≤ 21 := by omega
  have h : (i.val : ℝ) ≤ 21 := by exact_mod_cast hi
  have h0 : (0 : ℝ) ≤ i.val := Nat.cast_nonneg _
  unfold ell index
  push_cast
  constructor <;> linarith only [h, h0]

theorem vertexTest_sound {i : Fin 22} {s t : ℕ}
    (h : vertexTest s t (index i) (price i) = true) :
    co (ell i) * ((s : ℝ) / 100000000) + ell i * ((t : ℝ) / 100000000)
      ≤ 1 - ell i * loss i := by
  unfold vertexTest at h
  obtain ⟨hp, hsq⟩ := of_decide_eq_true h
  have hp' : (index i : ℝ) * (t + (price i : ℝ)) ≤ 2000 * 100000000 := by
    exact_mod_cast hp
  have hsq' : (2000 : ℝ) ^ 2 * (s : ℝ) ^ 2 +
      2 * (2000 * 100000000) * (index i * (t + (price i : ℝ))) ≤
      (2000 * 100000000) ^ 2 + (index i * (t + (price i : ℝ))) ^ 2 +
      (index i : ℝ) ^ 2 * (s : ℝ) ^ 2 := by
    exact_mod_cast hsq
  obtain ⟨hl, hu⟩ := ell_bounds i
  have hrad : 0 ≤ 1 - ell i ^ 2 := by nlinarith only [hl, hu]
  apply (le_sub_iff_add_le).mp
  apply le_of_sq_le_sq
  · unfold co
    rw [mul_pow, Real.sq_sqrt hrad]
    unfold ell loss
    rw [← sub_nonneg]
    refine le_trans (div_nonneg (sub_nonneg.mpr hsq')
      (by norm_num : (0 : ℝ) ≤ (2000 * 100000000) ^ 2)) ?_
    exact le_of_eq (by ring)
  · unfold ell loss
    refine le_trans (div_nonneg (sub_nonneg.mpr hp')
      (by norm_num : (0 : ℝ) ≤ 2000 * 100000000)) ?_
    exact le_of_eq (by ring)

/-! ## Orthonormal frame and the endpoint signs -/

noncomputable def w : Plane := ⟨-1 / 2, Real.sqrt 3 / 2⟩

noncomputable def k : Plane := ⟨Real.sqrt 3 / 2, 1 / 2⟩

noncomputable def L (c : ℝ) : Plane := (-1 / 2 : ℝ) • w + c • k

noncomputable def normal (x : ℝ) : Plane := co x • w + x • k

theorem normal_w (x : ℝ) : dot2 (normal x) w = co x := by
  have h : dot2 w w = 1 := by
    simp only [dot2_apply, w]
    nlinarith only [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  have h' : dot2 k w = 0 := by simp only [dot2_apply, k, w]; ring
  rw [normal, dot2_add_left, dot2_smul_left, dot2_smul_left, h, h']
  ring

theorem normal_k (x : ℝ) : dot2 (normal x) k = x := by
  have h : dot2 k k = 1 := by
    simp only [dot2_apply, k]
    nlinarith only [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  have h' : dot2 w k = 0 := by simp only [dot2_apply, w, k]; ring
  rw [normal, dot2_add_left, dot2_smul_left, dot2_smul_left, h, h']
  ring

theorem normal_unit {x : ℝ} (hx : x ^ 2 ≤ 1) : ‖normal x‖ = 1 := by
  have hs : ‖normal x‖ ^ 2 = 1 := by
    rw [← dot2_self]
    have heq : dot2 (normal x) (normal x) =
        dot2 (normal x) (co x • w + x • k) := rfl
    rw [heq]
    rw [dot2_add_right, dot2_smul_right, dot2_smul_right, normal_w, normal_k]
    unfold co
    nlinarith only [Real.sq_sqrt (sub_nonneg.mpr hx)]
  nlinarith only [hs, norm_nonneg (normal x)]

theorem normal_cross (v : Plane) (x : ℝ) :
    cross2 v (normal x) = dot2 v k * co x - dot2 v w * x := by
  simp only [cross2_apply, dot2_apply, normal, w, k, Complex.add_re, Complex.add_im,
    Complex.smul_re, Complex.smul_im, smul_eq_mul]
  ring

theorem co_ge {x : ℝ} (hx : 0 ≤ x) (hu : x ≤ 0.1) : 0.9 < co x := by
  have hrad : 0 ≤ 1 - x ^ 2 := by nlinarith only [hx, hu]
  unfold co
  nlinarith only [Real.sq_sqrt hrad, Real.sqrt_nonneg (1 - x ^ 2), hx, hu]

def Steeper (v : Plane) : Prop := 0 < dot2 v k ∧ dot2 v w ≤ 9 * dot2 v k

theorem cross_pos {v : Plane} (hv : Steeper v) {x : ℝ}
    (hx : 0 ≤ x) (hu : x ≤ 0.1) : 0 < cross2 v (normal x) := by
  rw [normal_cross, sub_pos]
  calc
    dot2 v w * x ≤ 9 * dot2 v k * x := mul_le_mul_of_nonneg_right hv.2 hx
    _ = dot2 v k * (9 * x) := by ring
    _ < dot2 v k * co x := mul_lt_mul_of_pos_left (by linarith [co_ge hx hu]) hv.1

theorem cross_order {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    0 ≤ cross2 (normal y) (normal x) := by
  have hco : co y ≤ co x := Real.sqrt_le_sqrt (by nlinarith only [hx, hxy])
  have hn : 0 ≤ co y := Real.sqrt_nonneg _
  rw [normal_cross, normal_k, normal_w, sub_nonneg, mul_comm (co y)]
  exact mul_le_mul hxy hco hn (hx.trans hxy)

structure Params where
  a : ℝ
  n : Plane
  U : Plane

noncomputable def Da (P : Params) : ℝ :=
  (P.a - Real.sqrt 3 / 2) / 2 + Real.sqrt (1 - (3 / 4 + Real.sqrt 3 / 2 * P.a) ^ 2)

noncomputable def tangent (P : Params) : Plane := Complex.I * P.n

noncomputable def oldNormal (P : Params) : Plane := P.n + (0.008823 : ℝ) • tangent P

noncomputable def newNormal (P : Params) : Plane := P.n + (0.0134 : ℝ) • tangent P

noncomputable def oldEnd (P : Params) : Facet :=
  ⟨oldNormal P, ‖oldNormal P‖ + dot2 (oldNormal P) (L (P.a + 0.0006681))⟩

noncomputable def newEnd (P : Params) : Facet :=
  ⟨newNormal P, (oldEnd P).h + 0.004577 * (dot2 (tangent P) P.U - 0.00659)⟩

noncomputable def tangential (P : Params) (p : Plane) : ℝ := dot2 (tangent P) (P.U - p)

/-- The signed distance to the new line equals the old residual plus
0.004577 times the distance from the tangential pivot. -/
theorem pivot_identity (P : Params) (p : Plane) :
    dot2 (newEnd P).n p - (newEnd P).h =
    dot2 (oldEnd P).n p - (oldEnd P).h + 0.004577 * (0.00659 - tangential P p) := by
  simp only [tangential, oldEnd, newEnd, oldNormal, newNormal,
    dot2_add_left, dot2_smul_left, dot2_sub_right]
  ring

theorem before_pivot {P : Params} {p : Plane}
    (h : (oldEnd P).admits p) (h' : ¬ (newEnd P).admits p) :
    tangential P p < 0.00659 := by
  unfold Facet.admits at h h'
  linarith only [h, lt_of_not_ge h', pivot_identity P p]

/-- This is the only region where the extra long support needs an argument. -/
def Tip (P : Params) (K : Set Plane) : Prop :=
  ∀ p ∈ K, tangential P p < 0.00659 → (newEnd P).admits p

theorem complete_tip {P : Params} {K : Set Plane} (hK : IsOrbiform K)
    (h : (oldEnd P).holds K) (ht : Tip P K) : (newEnd P).holds K := by
  apply (holds_iff hK _).mpr
  intro z hz
  by_contra hbad
  exact hbad (ht z hz (before_pivot ((holds_iff hK _).mp h z hz) hbad))

noncomputable def cut (P : Params) (x R : ℝ) : Facet :=
  ⟨normal x, dot2 (normal x) (L (Da P)) + (1 - x * R)⟩

noncomputable def target (P : Params) (i : Fin 22) : Facet := cut P (ell i) (loss i)

noncomputable def apex (P : Params) (s t : ℕ) : Plane :=
  L (Da P) + (((s : ℝ) / 100000000) • w + ((t : ℝ) / 100000000) • k)

theorem apex_projection (P : Params) (s t : ℕ) (x : ℝ) :
    dot2 (normal x) (apex P s t) =
      dot2 (normal x) (L (Da P)) +
      (co x * ((s : ℝ) / 100000000) + x * ((t : ℝ) / 100000000)) := by
  rw [apex, dot2_add_right, dot2_add_right, dot2_smul_right, dot2_smul_right,
    normal_w, normal_k]
  ring

/-- Conditions involving only the two long endpoints, with one lower bound
on the contact height. No quantified family of target prices is assumed. -/
structure Endpoints (P : Params) : Prop where
  height : 0.14241878 ≤ Da P
  oldSlope : Steeper (oldEnd P).n
  oldOffset : (oldEnd P).h ≤ dot2 (oldEnd P).n (apex P 99661410 7420280)
  newSlope : Steeper (newEnd P).n
  newOffset : (newEnd P).h ≤ dot2 (newEnd P).n (apex P 99674199 7311478)

/-! ## Transfer to all 22 supports, without changing position -/

theorem transfer {P : Params} {K : Set Plane} (hK : IsOrbiform K)
    {v : Facet} {j R : ℝ} {s t : ℕ}
    (h0 : 0 ≤ j) (h1 : j ≤ 0.0895)
    (hs : Steeper v.n) (hv : v.holds K) (hq : (cut P j R).holds K)
    (hx : v.h ≤ dot2 v.n (apex P s t))
    (ha : 1 - j * R ≤ co j * ((s : ℝ) / 100000000) + j * ((t : ℝ) / 100000000))
    (i : Fin 22) (ht : vertexTest s t (index i) (price i) = true) :
    (target P i).holds K := by
  obtain ⟨hi, hu⟩ := ell_bounds i
  apply support_apex hK hq hv (X := apex P s t)
  · exact cross_pos hs h0 (by linarith only [h1])
  · exact (cross_pos hs (show 0 ≤ ell i by linarith only [hi]) hu).le
  · exact cross_order h0 (h1.trans hi)
  · change dot2 (normal j) (L (Da P)) + (1 - j * R) ≤ dot2 (normal j) _
    rw [apex_projection]
    exact add_le_add le_rfl ha
  · exact hx
  · change dot2 (normal (ell i)) _ ≤
      dot2 (normal (ell i)) (L (Da P)) + (1 - ell i * loss i)
    rw [apex_projection]
    exact add_le_add le_rfl (vertexTest_sound ht)

theorem from_static {P : Params} {K : Set Plane} (hK : IsOrbiform K)
    (hc : Endpoints P) (hv : (oldEnd P).holds K)
    (hq : (cut P 0.082 0.00801878).holds K) (i : Fin 22) : (target P i).holds K := by
  refine transfer hK (by norm_num) (by norm_num) hc.oldSlope hv hq hc.oldOffset ?_
    i (vertexTests i).1
  have hl : 0.996632329 ≤ co 0.082 := by
    unfold co
    apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
    rw [Real.sq_sqrt (by norm_num)]
    norm_num
  linarith only [hl]

theorem from_moved {P : Params} {K : Set Plane} (hK : IsOrbiform K)
    (hc : Endpoints P) (hv : (newEnd P).holds K)
    (hq : (cut P 0.0895 0.0079815228).holds K) (i : Fin 22) : (target P i).holds K := by
  refine transfer hK (by norm_num) le_rfl hc.newSlope hv hq hc.newOffset ?_
    i (vertexTests i).2
  have hl : 0.995986822 ≤ co 0.0895 := by
    unfold co
    apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
    rw [Real.sq_sqrt (by norm_num)]
    norm_num
  linarith only [hl]

/-- An actual contact with height ≤ 0.1344 supplies the first auxiliary support. -/
theorem contact_static {P : Params} {K : Set Plane} (hK : IsOrbiform K)
    (hc : Endpoints P) {c : ℝ} (h : L c ∈ K) (h' : c ≤ 0.1344) :
    (cut P 0.082 0.00801878).holds K := by
  apply (holds_iff hK _).mpr
  intro z hz
  have hd : ‖z - L c‖ ≤ 1 := by simpa only [dist_eq_norm] using hK.2.1 z hz (L c) h
  have hu : ‖normal 0.082‖ = 1 := normal_unit (by norm_num)
  have hm := (dot2_le_norm_of_unit hu (z - L c)).trans hd
  rw [dot2_sub_right] at hm
  change dot2 (normal 0.082) z ≤
    dot2 (normal 0.082) (L (Da P)) + (1 - 0.082 * 0.00801878)
  simp only [L, dot2_add_right, dot2_smul_right, normal_k] at hm ⊢
  linarith only [hm, hc.height, h']

/-- A static violation forces the contact above the cutoff, provided the old
long support has passed. -/
theorem static_failure {P : Params} {K : Set Plane} (hK : IsOrbiform K)
    (hc : Endpoints P) (hv : (oldEnd P).holds K) {c : ℝ} (h : L c ∈ K)
    {i : Fin 22} (bad : ¬ (target P i).holds K) : 0.1344 < c := by
  by_contra! hn
  exact bad (from_static hK hc hv (contact_static hK hc h hn) i)

/-- Alternatives for a single set K. The last alternative is the ordinary
direct branch, whose direction-specific estimates are still required. -/
def Branch (P : Params) (K : Set Plane) : Prop :=
  (∃ c : ℝ, L c ∈ K ∧ c ≤ 0.1344) ∨
  (cut P 0.082 0.00801878).holds K ∨
  (cut P 0.0895 0.0079815228).holds K ∨
  (∀ i : Fin 22, (target P i).holds K)

def InBox (K : Set Plane) : Prop := ∀ z ∈ K, |z.re| ≤ 1 ∧ |z.im| ≤ 1

structure Seed (P : Params) (kept : Set Facet) (K : Set Plane) : Prop where
  bounds : InBox K
  previous : ∀ r ∈ kept, r.holds K
  old : (oldEnd P).holds K
  tip : Tip P K
  branch : Branch P K

def augmented (P : Params) (kept : Set Facet) : Set Facet :=
  {r | r ∈ kept ∨ r = oldEnd P ∨ r = newEnd P ∨ ∃ i : Fin 22, r = target P i}

theorem common_supports {P : Params} {K : Set Plane} {kept : Set Facet}
    (hK : IsOrbiform K) (hc : Endpoints P) (seed : Seed P kept K) :
    ∀ r ∈ augmented P kept, r.holds K := by
  have hn := complete_tip hK seed.old seed.tip
  rintro r (hr | rfl | rfl | ⟨i,rfl⟩)
  · exact seed.previous r hr
  · exact seed.old
  · exact hn
  · rcases seed.branch with ⟨c,h,hle⟩ | h | h | h
    · exact from_static hK hc seed.old (contact_static hK hc h hle) i
    · exact from_static hK hc seed.old h i
    · exact from_moved hK hc hn h i
    · exact h i

/-! ## Outward rounding and the original covering problem -/

def Outward (p q : Facet) : Prop :=
  p.h + (|q.n.re - p.n.re| + |q.n.im - p.n.im|) ≤ q.h

theorem outward_admits {K : Set Plane} (hb : InBox K) {z : Plane} (hz : z ∈ K)
    {p q : Facet} (ho : Outward p q) (hp : p.admits z) : q.admits z := by
  have aux : ∀ a b : ℝ, |b| ≤ 1 → a * b ≤ |a| := by
    intro a b h
    calc
      a * b ≤ |a * b| := le_abs_self _
      _ = |a| * |b| := abs_mul _ _
      _ ≤ |a| * 1 := mul_le_mul_of_nonneg_left h (abs_nonneg _)
      _ = |a| := mul_one _
  change dot2 q.n z ≤ q.h
  calc
    _ = dot2 p.n z + ((q.n.re - p.n.re) * z.re + (q.n.im - p.n.im) * z.im) := by
      simp only [dot2_apply]
      ring
    _ ≤ p.h + (|q.n.re - p.n.re| + |q.n.im - p.n.im|) :=
      add_le_add hp (add_le_add (aux _ _ (hb z hz).1) (aux _ _ (hb z hz).2))
    _ ≤ _ := ho

def poly (rows : Set Facet) : Set Plane := {z | ∀ p ∈ rows, p.admits z}

theorem convex_poly (rows : Set Facet) : Convex ℝ (poly rows) := by
  intro z hz y hy a b ha hb hab r hr
  change dot2 r.n (a • z + b • y) ≤ r.h
  rw [dot2_add_right, dot2_smul_right, dot2_smul_right]
  calc
    _ ≤ a * r.h + b * r.h :=
      add_le_add (mul_le_mul_of_nonneg_left (hz r hr) ha)
        (mul_le_mul_of_nonneg_left (hy r hr) hb)
    _ = r.h := by rw [← add_mul, hab, one_mul]

def WidthOne (M : Set Plane) : Prop :=
  M.Nonempty ∧ IsCompact M ∧ Convex ℝ M ∧
  ∀ u : Plane, ‖u‖ = 1 → supportFn M u + supportFn M (-u) = 1

theorem width_of_orbiform {M : Set Plane} (h : IsOrbiform M) : WidthOne M :=
  ⟨h.1, h.isCompact, h.convex, fun _ hu => h.constant_width hu⟩

/-- One isometry per body, outside all the row quantifiers. -/
def Placement (P : Params) (kept : Set Facet) : Prop :=
  ∀ M : Set Plane, WidthOne M → ∃ g : Plane ≃ᵢ Plane, Seed P kept (g '' M)

def Rounding (P : Params) (kept rows : Set Facet) : Prop :=
  ∀ q ∈ rows, ∃ p ∈ augmented P kept, Outward p q

theorem placed_rows {P : Params} {kept rows : Set Facet} (hc : Endpoints P)
    (hp : Placement P kept) (hr : Rounding P kept rows) {M : Set Plane} (hM : IsOrbiform M) :
    ∃ g : Plane ≃ᵢ Plane, ∀ q ∈ rows, q.holds (g '' M) := by
  obtain ⟨g, seed⟩ := hp M (width_of_orbiform hM)
  have hK := hM.image_isometry g
  have hf := common_supports hK hc seed
  refine ⟨g, ?_⟩
  intro q hq
  obtain ⟨p, hp', ho⟩ := hr q hq
  apply (holds_iff hK q).mpr
  intro z hz
  exact outward_admits seed.bounds hz ho ((holds_iff hK p).mp (hf p hp') z hz)

theorem cover_of_rows {rows : Set Facet}
    (h : ∀ M : Set Plane, IsOrbiform M → ∃ g : Plane ≃ᵢ Plane, ∀ q ∈ rows, q.holds (g '' M))
    (S : Set ℂ) (hs : Metric.ediam S ≤ 1) :
    ∃ g : ℂ ≃ᵢ ℂ, g '' S ⊆ poly rows := by
  have hd : HasUnitDiameter S := by
    rw [← ENNReal.ofReal_one, Metric.ediam_le_iff] at hs
    simpa only [HasUnitDiameter, edist_le_ofReal (by norm_num : (0 : ℝ) ≤ 1)] using hs
  obtain ⟨M, hsub, hM⟩ := exists_orbiform_superset hd
  obtain ⟨g, hg⟩ := h M hM
  refine ⟨g, ?_⟩
  intro z hz q hq
  exact (holds_iff (hM.image_isometry g) q).mp (hg q hq) z (Set.image_mono hsub hz)

def Areas : Set ℝ≥0∞ :=
  {a : ℝ≥0∞ | ∃ K : Set ℂ, Convex ℝ K ∧
    (∀ S : Set ℂ, Metric.ediam S ≤ 1 → ∃ g : ℂ ≃ᵢ ℂ, g '' S ⊆ K) ∧ volume K = a}

theorem conditional_bound {P : Params} {kept rows : Set Facet} {b : ℝ}
    (hc : Endpoints P) (hp : Placement P kept) (hr : Rounding P kept rows)
    (ha : volume (poly rows) < ENNReal.ofReal b) :
    sInf Areas < ENNReal.ofReal b := by
  refine lt_of_le_of_lt ?_ ha
  exact csInf_le (OrderBot.bddBelow _)
    ⟨poly rows, convex_poly rows, cover_of_rows (fun _ h => placed_rows hc hp hr h), rfl⟩

theorem conditional_218_ediam {P : Params} {kept rows : Set Facet}
    (hc : Endpoints P) (hp : Placement P kept) (hr : Rounding P kept rows)
    (ha : volume (poly rows) < ENNReal.ofReal (0.84407416185983639547 : ℝ)) :
    sInf {a : ℝ≥0∞ | ∃ K : Set ℂ, Convex ℝ K ∧
      (∀ S : Set ℂ, Metric.ediam S ≤ 1 → ∃ g : ℂ ≃ᵢ ℂ, g '' S ⊆ K) ∧ volume K = a}
      < ENNReal.ofReal (0.84407416185983639547 : ℝ) :=
  conditional_bound hc hp hr ha

end UpperPlacement

#check UpperPlacement.conditional_218_ediam
#print axioms UpperPlacement.vertexTests
#print axioms UpperPlacement.support_between
#print axioms UpperPlacement.static_failure
#print axioms UpperPlacement.from_moved
#print axioms UpperPlacement.placed_rows
#print axioms UpperPlacement.conditional_218_ediam
