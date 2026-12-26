/- Adapted from G. Du's C_13b upper-bound formalization (Apache-2.0).
   Modified for the three-orientation rational 499-gon. See NOTICE. -/
module

public import LebesgueCover.Geom
public import LebesgueCover.PolygonSound

@[expose] public section

open Set Real Complex

namespace C13b.ZG

set_option maxHeartbeats 1300000
set_option maxRecDepth 6000

private lemma inIv_sq_nonneg (a : Iv) : 0 ≤ (ivSq a).1 := by
  unfold ivSq
  split_ifs with h1 h2 hm
  · have hnn : 0 ≤ a.1 * a.1 := Int.mul_nonneg h1 h1
    unfold divFloor divFloorNat
    cases h : a.1 * a.1 with
    | ofNat n => exact Int.natCast_nonneg _
    | negSucc n => omega
  · have hnn : 0 ≤ a.2 * a.2 := Int.mul_nonneg_of_nonpos_of_nonpos h2 h2
    unfold divFloor divFloorNat
    cases h : a.2 * a.2 with
    | ofNat n => exact Int.natCast_nonneg _
    | negSucc n => omega
  · exact le_rfl
  · exact le_rfl


def vNormIv (v : Vec2Iv) : Iv := ivSqrt (ivAdd (ivSq v.1) (ivSq v.2))

lemma inIv_norm2 {z : Plane} {e : Vec2Iv} (h : inVec2 z e) :
    inIv ‖z‖ (vNormIv e) := by
  have hs : 0 ≤ (ivAdd (ivSq e.1) (ivSq e.2)).1 :=
    add_nonneg (inIv_sq_nonneg _) (inIv_sq_nonneg _)
  have he : Real.sqrt (z.re ^ 2 + z.im ^ 2) = ‖z‖ := by
    rw [← Real.sqrt_sq (norm_nonneg z), Complex.sq_norm, Complex.normSq_apply, sq, sq]
  rw [← he]
  exact inIv_sqrt (inIv_add (inIv_sq h.1) (inIv_sq h.2)) hs

lemma project_disk {z : Plane} (n : Plane) (hz : ‖z‖ ≤ 1) : dot2 n z ≤ ‖n‖ :=
  (dot2_le_norm_mul_norm n z).trans (mul_le_of_le_one_right (norm_nonneg _) hz)

abbrev GuardIv := Vec2Iv × Iv

def Guarded (M : Set Plane) (g : GuardIv) : Prop :=
  ∃ n : Plane, ∃ d : ℝ, inVec2 n g.1 ∧ inIv d g.2 ∧ ∀ z ∈ M, dot2 n z ≤ d

def ArcBound (M : Set Plane) (ctr dir : Vec2Iv) : Prop :=
  ∃ c t w : Plane, inVec2 c ctr ∧ inVec2 t dir ∧ w ∈ M ∧
     ∀ n : Plane, 0 ≤ dot2 n t → dot2 n (w - c) ≤ 0

def arcCutIv (c n : Vec2Iv) : GuardIv := (n, ivAdd (vNormIv n) (v2Dot n c))

lemma ArcBound.cut {M : Set Plane} {ctr dir i : Vec2Iv} {n : Plane}
    (h : ArcBound M ctr dir) (hM : IsOrbiform M) (hn : inVec2 n i)
    (ht : 0 ≤ (v2Dot i dir).1) : Guarded M (arcCutIv ctr i) := by
  obtain ⟨c,t,w,hc,ht',hw,hproj⟩ := h
  refine ⟨n, ‖n‖ + dot2 n c, hn, inIv_add (inIv_norm2 hn) (inIv_v2Dot hn hc), ?_⟩
  intro z hz
  have h1 := project_disk n (norm_sub_le_one hM hz hw)
  have h2 := hproj n (nonneg_of_inIv (inIv_v2Dot hn ht') ht)
  rw [dot2_sub_right] at h1 h2
  linarith only [h1,h2]

lemma arc_from_shift {M : Set Plane} {c t w : Plane} {ctr dir : Vec2Iv} {r : ℝ}
    (hc : inVec2 c ctr) (ht : inVec2 t dir) (hw : w ∈ M)
    (hs : w - c = r • t) (hr : r ≤ 0) : ArcBound M ctr dir := by
  refine ⟨c,t,w,hc,ht,hw,?_⟩
  intro n hn
  rw [hs, dot2_smul_right]
  exact mul_nonpos_of_nonpos_of_nonneg hr hn

lemma n_arc {M : Set Plane} {b B : ℝ} {i : Iv}
    (hn : N_R b ∈ M) (hb : b ≤ B) (hB : inIv B i) :
    ArcBound M (NIv i) jIv := by
  apply arc_from_shift (N_in hB) j_in hn (r := b-B) _ (sub_nonpos.mpr hb)
  simp only [N_R]
  module

lemma l_arc {M : Set Plane} {c C : ℝ} {i : Iv}
    (hl : L_R c ∈ M) (hc : c ≤ C) (hC : inIv C i) :
    ArcBound M (LIv i) kIv := by
  apply arc_from_shift (L_in hC) k_in hl (r := c-C) _ (sub_nonpos.mpr hc)
  simp only [L_R]
  module

def testArc (p : ExactPlane) (ctr dir : Vec2Iv) : Bool :=
  decide (0 ≤ (v2Dot (v2Exact p) dir).1) && checkExactArcPlane p ctr

private lemma arc_plane_of_witness {M : Set Plane} (hM : IsOrbiform M)
    {p : ExactPlane} {ctr : Vec2Iv} {c w : Plane}
    (hc : inVec2 c ctr) (hchk : checkExactArcPlane p ctr = true)
    (hw : w ∈ M) (hdw : dot2 (planeVec p) (w - c) ≤ 0) {z : Plane} (hz : z ∈ M) :
    z ∈ exactPlaneSet p := by
  have hle := checkExactArcPlane_sound hc hchk (z := c + (z - w)) (by simpa using norm_sub_le_one hM hz hw)
  change dot2 (planeVec p) (c + (z - w)) ≤ planeOff p at hle
  change dot2 (planeVec p) z ≤ planeOff p
  rw [dot2_add_right, dot2_sub_right] at hle
  rw [dot2_sub_right] at hdw; linarith


lemma ArcBound.mem {M : Set Plane} {ctr dir : Vec2Iv} {p : ExactPlane}
    (h : ArcBound M ctr dir) (hM : IsOrbiform M) (hc : testArc p ctr dir = true) :
    M ⊆ exactPlaneSet p := by
  obtain ⟨c,t,w,ic,it,hw,hd⟩ := h
  simp only [testArc, Bool.and_eq_true, decide_eq_true_eq] at hc
  intro z hz
  exact arc_plane_of_witness hM ic hc.2 hw
    (hd _ (nonneg_of_inIv (inIv_v2Dot (planeVec_inVec2 p) it) hc.1)) hz

def testCone (p : ExactPlane) (a b : GuardIv) : Bool :=
  let D := v2Cross a.1 b.1
  let s := v2Cross (v2Exact p) b.1
  let t := v2Cross a.1 (v2Exact p)
  decide (0 < D.1) && decide (0 ≤ s.1) && decide (0 ≤ t.1) &&
    decide ((ivAdd (ivMul s a.2) (ivMul t b.2)).2 ≤ (ivMul D (p.2.2, p.2.2)).1)

lemma Guarded.cone {M : Set Plane} {a b : GuardIv} {p : ExactPlane}
    (ha : Guarded M a) (hb : Guarded M b)
    (hc : testCone p a b = true) : M ⊆ exactPlaneSet p := by
  obtain ⟨n,d,hin,hid,hn⟩ := ha
  obtain ⟨m,e,him,hie,hm⟩ := hb
  simp only [testCone, Bool.and_eq_true, decide_eq_true_eq] at hc
  have hD := inIv_v2Cross hin him
  have hs := inIv_v2Cross (planeVec_inVec2 p) him
  have ht := inIv_v2Cross hin (planeVec_inVec2 p)
  have hpos := pos_of_inIv hD hc.1.1.1
  have hsp := nonneg_of_inIv hs hc.1.1.2
  have htp := nonneg_of_inIv ht hc.1.2
  have hoff : inIv (planeOff p) (p.2.2,p.2.2) := ⟨le_rfl,le_rfl⟩
  have hu : cross2 (planeVec p) m * d + cross2 n (planeVec p) * e ≤
      cross2 n m * planeOff p := by
    refine (inIv_add (inIv_mul hs hid) (inIv_mul ht hie)).2.trans
      (le_trans ?_ (inIv_mul hD hoff).1)
    exact (div_le_div_iff_of_pos_right one_pos_R).mpr (by exact_mod_cast hc.2)
  intro z hz
  change dot2 (planeVec p) z ≤ planeOff p
  apply le_of_mul_le_mul_left _ hpos
  have hid' : cross2 n m * dot2 (planeVec p) z =
      cross2 (planeVec p) m * dot2 n z + cross2 n (planeVec p) * dot2 m z := by
    simp only [cross2, dot2]
    ring
  rw [hid']
  exact (add_le_add (mul_le_mul_of_nonneg_left (hn z hz) hsp)
      (mul_le_mul_of_nonneg_left (hm z hz) htp)).trans hu

/-- The lower chord and the central upper chord are tested by their two endpoints. -/
def LeavesLL (M : Set Plane) : Prop := ∃ z ∈ M, dLL_R < dot2 nLL_R z

def LeavesRU (M : Set Plane) : Prop := ∃ z ∈ M, dRU_R < dot2 nRU_R z

lemma half_guard {M : Set Plane} {n : Plane} {iv : Vec2Iv}
    (hi : inVec2 n iv) (h : ∀ z ∈ M, dot2 n z ≤ 1 / 2) :
    Guarded M (iv, HALF_IV) := ⟨n, 1 / 2, hi, inIv_half, h⟩

lemma hex_u_guard {M : Set Plane} (h : M ⊆ regHex) : Guarded M (uIv, HALF_IV) :=
  half_guard u_in (fun z hz => by simpa only [u_R_eq_unitVec] using (h hz).1)
lemma hex_v_guard {M : Set Plane} (h : M ⊆ regHex) : Guarded M (vIv, HALF_IV) :=
  half_guard v_in (fun z hz => by simpa only [v_R_eq_unitVec] using (h hz).2.1)
lemma hex_w_guard {M : Set Plane} (h : M ⊆ regHex) : Guarded M (wIv, HALF_IV) :=
  half_guard w_in (fun z hz => by simpa only [w_R_eq_unitVec] using (h hz).2.2.1)
lemma hex_nu_guard {M : Set Plane} (h : M ⊆ regHex) : Guarded M (v2Neg uIv, HALF_IV) :=
  half_guard (inVec2_neg u_in) (fun z hz => by simpa only [neg_u_R_eq_unitVec] using (h hz).2.2.2.1)
lemma hex_nv_guard {M : Set Plane} (h : M ⊆ regHex) : Guarded M (v2Neg vIv, HALF_IV) :=
  half_guard (inVec2_neg v_in) (fun z hz => by simpa only [neg_v_R_eq_unitVec] using (h hz).2.2.2.2.1)
lemma hex_nw_guard {M : Set Plane} (h : M ⊆ regHex) : Guarded M (v2Neg wIv, HALF_IV) :=
  half_guard (inVec2_neg w_in) (fun z hz => by simpa only [neg_w_R_eq_unitVec] using (h hz).2.2.2.2.2)

end C13b.ZG
