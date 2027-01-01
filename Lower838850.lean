import LowerRoots
import Mathlib.Topology.EMetricSpace.Diam
import Mathlib.Analysis.Convex.Topology
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.NormNum

/-! Local geometry and integer clipping for a single bridge replacement. -/

namespace C13b.LowerBridge27

/-- Replace the bridge from `x` to `z` by two bridges through this point. -/
noncomputable def bridgePoint (x y z : Plane) (a d b : ℝ) : Plane :=
  (a / (a + d + b)) • x + (d / (a + d + b)) • y + (b / (a + d + b)) • z

theorem bridgePoint_mem {K : Set Plane} (hK : Convex ℝ K) {x y z : Plane}
    (hx : x ∈ K) (hy : y ∈ K) (hz : z ∈ K) {a d b : ℝ}
    (ha : 0 ≤ a) (hd : 0 ≤ d) (hb : 0 ≤ b) (hR : 0 < a + d + b) :
    bridgePoint x y z a d b ∈ K := by
  have add_mem := convex_iff_add_mem.mp hK
  by_cases h : a + d = 0
  · have ha0 : a = 0 := by linarith
    have hd0 : d = 0 := by linarith
    have hb' : b ≠ 0 := by linarith
    simpa [bridgePoint, ha0, hd0, hb'] using hz
  · have had : 0 < a + d := lt_of_le_of_ne (add_nonneg ha hd) (Ne.symm h)
    have hxy : (a / (a + d)) • x + (d / (a + d)) • y ∈ K :=
      add_mem hx hy (div_nonneg ha had.le) (div_nonneg hd had.le) (by
        rw [← add_div, div_self h])
    have hxyz : ((a + d) / (a + d + b)) •
          ((a / (a + d)) • x + (d / (a + d)) • y) + (b / (a + d + b)) • z ∈ K :=
      add_mem hxy hz (div_nonneg had.le hR.le) (div_nonneg hb hR.le) (by
        rw [← add_div, div_self hR.ne'])
    have cancel (q : ℝ) : (a + d) / (a + d + b) * (q / (a + d)) = q / (a + d + b) := by
      field_simp [h, hR.ne']
    simpa only [bridgePoint, smul_add, smul_smul, cancel] using hxyz

theorem cross_bridge_left (x y z : Plane) (a d b : ℝ) :
    cross2 x (bridgePoint x y z a d b) =
      (d * cross2 x y + b * cross2 x z) / (a + d + b) := by
  simp only [bridgePoint, cross2_apply, Complex.add_re, Complex.add_im,
    Complex.smul_re, Complex.smul_im, smul_eq_mul, div_eq_mul_inv]
  ring

theorem cross_bridge_right (x y z : Plane) (a d b : ℝ) :
    cross2 (bridgePoint x y z a d b) z =
      (d * cross2 y z + a * cross2 x z) / (a + d + b) := by
  simp only [bridgePoint, cross2_apply, Complex.add_re, Complex.add_im,
    Complex.smul_re, Complex.smul_im, smul_eq_mul, div_eq_mul_inv]
  ring

/-- The two replacement bridges are positive from the three certified lower bounds. -/
theorem cross_bridge_pos {x y z : Plane} {a d b s f g : ℝ}
    (ha : 0 ≤ a) (hd : 0 ≤ d) (hb : 0 ≤ b) (hR : 0 < a + d + b)
    (hs : s ≤ cross2 x z) (hf : f ≤ cross2 x y) (hg : g ≤ cross2 y z)
    (hl : 0 < d * f + b * s) (hr : 0 < d * g + a * s) :
    0 < cross2 x (bridgePoint x y z a d b) ∧
      0 < cross2 (bridgePoint x y z a d b) z := by
  rw [cross_bridge_left, cross_bridge_right]
  exact ⟨div_pos (lt_of_lt_of_le hl (add_le_add (mul_le_mul_of_nonneg_left hf hd)
    (mul_le_mul_of_nonneg_left hs hb))) hR,
    div_pos (lt_of_lt_of_le hr (add_le_add (mul_le_mul_of_nonneg_left hg hd)
      (mul_le_mul_of_nonneg_left hs ha))) hR⟩

/-- The signed change in twice the area of the bridge triangle. -/
theorem bridge_doubleArea_delta (x y z : Plane) (a d b : ℝ) (hR : a + d + b ≠ 0) :
    cross2 x (bridgePoint x y z a d b) + cross2 (bridgePoint x y z a d b) z -
      cross2 x z =
      d / (a + d + b) * (cross2 x y + cross2 y z - cross2 x z) := by
  rw [cross_bridge_left, cross_bridge_right]
  field_simp [hR]
  ring

/-- Exact integer clipping coefficient before the overflow cap is applied. -/
def clippingWeight (d s f : ℤ) : ℤ := if 0 < f then 0 else 1 + (-d * f) / s

theorem clippingWeight_spec {d s f : ℤ} (hd : 0 < d) (hs : 0 < s) :
    0 ≤ clippingWeight d s f ∧ 0 < d * f + clippingWeight d s f * s := by
  by_cases hf : 0 < f
  · simpa [clippingWeight, hf] using mul_pos hd hf
  · rw [clippingWeight, if_neg hf]
    have hn : 0 ≤ -d * f := by
      calc
        0 ≤ d * (-f) := mul_nonneg hd.le (neg_nonneg.mpr (le_of_not_gt hf))
        _ = -d * f := by ring
    refine ⟨by have := Int.ediv_nonneg hn hs.le; omega, ?_⟩
    have hremainder := Int.emod_lt_of_pos (-d * f) hs
    have hdecomp := Int.emod_add_ediv_mul (-d * f) s
    nlinarith only [hremainder, hdecomp]

end C13b.LowerBridge27

open scoped BigOperators

namespace C13b

/-- Choose the endpoint opposite to the sign of the coefficient. The tie at zero
is harmless. -/
noncomputable def minimizingSign (a : ℝ) : ℝ := if 0 ≤ a then -1 else 1

theorem minimizingSign_isSign (a : ℝ) : minimizingSign a = -1 ∨ minimizingSign a = 1 := by
  by_cases ha : 0 ≤ a <;> simp [minimizingSign, ha]

/-- A fixed coefficient dominates a perturbation of smaller absolute value.
The same endpoint minimizes the affine slice for every such perturbation. -/
theorem affine_le_of_coefficient_dominance {a b t : ℝ} (c : ℝ)
    (h : |b| ≤ |a|) (ht : -1 ≤ t ∧ t ≤ 1) :
    c + (a + b) * minimizingSign a ≤ c + (a + b) * t := by
  by_cases ha : 0 ≤ a
  · have hb : -a ≤ b := (abs_le.mp (by simpa [abs_of_nonneg ha] using h : |b| ≤ a)).1
    have hab : 0 ≤ a + b := by linarith
    have hm := mul_le_mul_of_nonneg_left ht.1 hab
    rw [minimizingSign, if_pos ha]
    linarith only [hm]
  · have hb : b ≤ -a := (abs_le.mp (by simpa [abs_of_neg (lt_of_not_ge ha)] using h : |b| ≤ -a)).2
    have hab : a + b ≤ 0 := by linarith
    have hm := mul_le_mul_of_nonpos_left ht.2 hab
    rw [minimizingSign, if_neg ha]
    linarith only [hm]

/-- The usual dominance test for one coordinate of a quadratic form. The sum
represents its mixed coefficients with the other, fixed coordinates. -/
theorem affine_le_of_sum_abs_le {ι : Type*} (s : Finset ι) (w z : ι → ℝ)
    (a c : ℝ) {t : ℝ} (hz : ∀ j ∈ s, |z j| ≤ 1)
    (ha : ∑ j ∈ s, |w j| ≤ |a|) (ht : -1 ≤ t ∧ t ≤ 1) :
    c + (a + ∑ j ∈ s, w j * z j) * minimizingSign a ≤
      c + (a + ∑ j ∈ s, w j * z j) * t := by
  apply affine_le_of_coefficient_dominance c _ ht
  calc
    |∑ j ∈ s, w j * z j| ≤ ∑ j ∈ s, |w j * z j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j ∈ s, |w j| := by
      refine Finset.sum_le_sum fun j hj => ?_
      rw [abs_mul]
      simpa using mul_le_mul_of_nonneg_left (hz j hj) (abs_nonneg (w j))
    _ ≤ |a| := ha

/-- Every point of the unit cube can be moved to a sign vertex without raising
the value of a function that is affine in each coordinate on the cube. -/
theorem exists_sign_vertex_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : (ι → ℝ) → ℝ)
    (hf : ∀ x : ι → ℝ, (∀ i, -1 ≤ x i ∧ x i ≤ 1) → ∀ i : ι,
      ∃ a c : ℝ, ∀ t : ℝ, (-1 ≤ t ∧ t ≤ 1) → f (Function.update x i t) = c + a * t)
    (x : ι → ℝ) (hx : ∀ i, -1 ≤ x i ∧ x i ≤ 1) :
    ∃ y : ι → ℝ, (∀ i, y i = -1 ∨ y i = 1) ∧ f y ≤ f x := by
  have round (s : Finset ι) : ∃ y : ι → ℝ, (∀ i, -1 ≤ y i ∧ y i ≤ 1) ∧
      (∀ i ∈ s, y i = -1 ∨ y i = 1) ∧ f y ≤ f x := by
    induction s using Finset.induction_on with
    | empty => exact ⟨x, hx, by simp, le_rfl⟩
    | @insert i s hi ih =>
      obtain ⟨y, hy, hcorners, hyx⟩ := ih
      obtain ⟨a, c, ha⟩ := hf y hy i
      let endpoint := minimizingSign a
      let z := Function.update y i endpoint
      have hs : endpoint = -1 ∨ endpoint = 1 := minimizingSign_isSign a
      have he : -1 ≤ endpoint ∧ endpoint ≤ 1 := by
        rcases hs with h | h <;> rw [h] <;> norm_num
      have hle : f z ≤ f y := calc
        f z = c + a * endpoint := ha endpoint he
        _ ≤ c + a * y i := by
          simpa only [add_zero] using
            (affine_le_of_coefficient_dominance (a := a) (b := 0) c
              (by simp) (hy i))
        _ = f y := by simpa only [Function.update_eq_self] using (ha (y i) (hy i)).symm
      refine ⟨z, ?_, ?_, hle.trans hyx⟩
      · intro j
        by_cases hj : j = i
        · subst j
          simpa only [z, Function.update_self] using he
        · simpa only [z, Function.update_of_ne hj] using hy j
      · intro j hj
        rcases Finset.mem_insert.mp hj with hji | hjs
        · subst j
          simpa only [z, Function.update_self] using hs
        · have hji : j ≠ i := by
            intro eq
            subst j
            exact hi hjs
          simpa only [z, Function.update_of_ne hji] using hcorners j hjs
  obtain ⟨y, _, hy, hvalue⟩ := round Finset.univ
  exact ⟨y, fun i => hy i (Finset.mem_univ i), hvalue⟩

end C13b

open Set MeasureTheory
open scoped ENNReal BigOperators
namespace C13b.LowerPieces27

/-- Intersection of all unit disks containing S. -/
def unitHull (S : Set Plane) : Set Plane :=
  {x | ∀ p : Plane, (∀ s ∈ S, dist p s ≤ 1) → dist x p ≤ 1}

theorem subset_unitHull (S : Set Plane) : S ⊆ unitHull S := by
  intro x hx p hp
  rw [dist_comm]
  exact hp x hx

/-- It suffices to test centers in S, then use one hull point as a center.
    This argument needs no choice of a maximal extension. -/
theorem unitHull_diameter {S : Set Plane} (h : HasUnitDiameter S) :
    HasUnitDiameter (unitHull S) := by
  intro x hx y hy
  apply hx y
  intro p hp
  exact hy p (h p hp)

/-- Relative to the arc center, u and v are its two endpoints and t • w is
    a point on their chord. The radial point w lies in every disk of the same
    radius covering u and v. -/
theorem arc_membership {R a b t : ℝ} {p u v w : Plane}
    (hu : ‖u‖ = R) (hv : ‖v‖ = R) (hw : ‖w‖ = R)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (ht : 0 < t) (ht' : t ≤ 1) (hchord : t • w = a • u + b • v)
    (hpu : ‖p - u‖ ≤ R) (hpv : ‖p - v‖ ≤ R) : ‖p - w‖ ≤ R := by
  have hR : 0 ≤ R := hu ▸ norm_nonneg u
  have h (q : Plane) (hq : ‖q‖ = R) (hp : ‖p - q‖ ≤ R) : ‖p‖ ^ 2 ≤ 2 * dot2 p q := by
    have hs := pow_le_pow_left₀ (norm_nonneg (p - q)) hp 2
    rw [norm_sub_sq_dot2, hq] at hs
    linarith
  have mix : ‖p‖ ^ 2 ≤ t * (2 * dot2 p w) := calc
    ‖p‖ ^ 2 = a * ‖p‖ ^ 2 + b * ‖p‖ ^ 2 := by rw [← add_mul, hab, one_mul]
    _ ≤ a * (2 * dot2 p u) + b * (2 * dot2 p v) :=
      add_le_add (mul_le_mul_of_nonneg_left (h u hu hpu) ha)
        (mul_le_mul_of_nonneg_left (h v hv hpv) hb)
    _ = 2 * dot2 p (a • u + b • v) := by
      rw [dot2_add_right, dot2_smul_right, dot2_smul_right]
      ring
    _ = t * (2 * dot2 p w) := by rw [← hchord, dot2_smul_right]; ring
  have hd : 0 ≤ 2 * dot2 p w := by
    by_contra! hneg
    exact (not_lt_of_ge ((sq_nonneg ‖p‖).trans mix)) (mul_neg_of_pos_of_neg ht hneg)
  have hproj := mix.trans (mul_le_of_le_one_left hd ht')
  have hs : ‖p - w‖ ^ 2 ≤ R ^ 2 := by rw [norm_sub_sq_dot2, hw]; linarith
  nlinarith [norm_nonneg (p - w)]

/-- A positive bridge gives a triangle of the signed area used by the proof. -/
theorem triangle_in_cover {K : Set Plane} (hK : Convex ℝ K) {u v : Plane}
    (h0 : (0 : Plane) ∈ K) (hu : u ∈ K) (hv : v ∈ K) (hc : 0 ≤ cross2 u v) :
    convexHull ℝ ({0, u, v} : Set Plane) ⊆ K ∧
    volume (convexHull ℝ ({0, u, v} : Set Plane)) = ENNReal.ofReal (cross2 u v / 2) := by
  constructor
  · apply convexHull_min _ hK
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl
    · exact h0
    · exact hu
    · exact hv
  · rw [volume_triangle_zero, abs_of_nonneg hc]

/-- Sectors need be disjoint only up to sets of area zero. -/
theorem pieces_bound {ι : Type*} (s : Finset ι) (pieces : ι → Set Plane)
    (lower : ι → ℝ≥0∞) (K : Set Plane)
    (contained : ∀ i ∈ s, pieces i ⊆ K)
    (paid : ∀ i ∈ s, lower i ≤ volume (pieces i))
    (hm : ∀ i ∈ s, MeasurableSet (pieces i))
    (hd : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → AEDisjoint volume (pieces i) (pieces j)) :
    ∑ i ∈ s, lower i ≤ volume K := by
  have hu : (⋃ i ∈ s, pieces i) ⊆ K := iUnion₂_subset contained
  calc
    ∑ i ∈ s, lower i ≤ ∑ i ∈ s, volume (pieces i) := Finset.sum_le_sum paid
    _ = volume (⋃ i ∈ s, pieces i) :=
      (measure_biUnion_finset₀ (μ := volume) (f := pieces) (s := s)
        (fun i hi j hj ne => hd i hi j hj ne) (fun i hi => (hm i hi).nullMeasurableSet)).symm
    _ ≤ volume K := measure_mono hu

/-- The different columns may overlap completely. Only their individual bounds
    and the nonnegative weights enter the final estimate. -/
theorem weighted_bound {ι : Type*} (s : Finset ι) (w a : ι → ℝ) {b A : ℝ}
    (hn : ∀ i ∈ s, 0 ≤ w i) (hw : 0 < ∑ i ∈ s, w i)
    (ha : ∀ i ∈ s, a i ≤ A) (hb : b * ∑ i ∈ s, w i ≤ ∑ i ∈ s, w i * a i) :
    b ≤ A := by
  apply le_of_mul_le_mul_right _ hw
  refine hb.trans ?_
  rw [mul_comm A, Finset.sum_mul]
  exact Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (ha i hi) (hn i hi)

end C13b.LowerPieces27

open Set MeasureTheory
open scoped ENNReal
namespace C13b.LowerWedges27

open LowerBridge27 LowerPieces27

/-- A fixed positively oriented short arc stays in the unit ball hull.
    The center o of the arc need not be a point of the original test set. -/
theorem arc_in_unitHull {S : Set Plane} {o u v w : Plane} {a b t : ℝ}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (ht : 0 < t) (hchord : t • w = a • u + b • v)
    (hleft : o + u ∈ unitHull S) (hright : o + v ∈ unitHull S) :
    o + w ∈ unitHull S := by
  have ht' : t ≤ 1 := calc
    t = ‖t • w‖ := by rw [norm_smul, Real.norm_of_nonneg ht.le, hw, mul_one]
    _ = ‖a • u + b • v‖ := by rw [hchord]
    _ ≤ ‖a • u‖ + ‖b • v‖ := norm_add_le _ _
    _ = 1 := by
      rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb,
        hu, hv, mul_one, mul_one, hab]
  intro p hp
  have eu := hleft p hp
  have ev := hright p hp
  rw [dist_comm, dist_eq_norm, sub_add_eq_sub_sub] at eu ev ⊢
  exact arc_membership hu hv hw ha hb hab ht ht' hchord eu ev

noncomputable def triangle (x y : Plane) := convexHull ℝ ({0, x, y} : Set Plane)

theorem triangle_measurable (x y : Plane) : MeasurableSet (triangle x y) := by
  have hf : ({0, x, y} : Set Plane).Finite := by simp
  exact (hf.isCompact_convexHull ℝ).isClosed.measurableSet

theorem determinant_linear (u : Plane) : IsLinearMap ℝ (cross2 u) := by
  constructor
  · intro x y
    simp only [cross2_apply, Complex.add_re, Complex.add_im]
    ring
  · intro t x
    exact cross2_smul_right u t x

theorem triangle_side {u x y : Plane} (hx : 0 ≤ cross2 u x) (hy : 0 ≤ cross2 u y) :
    triangle x y ⊆ {p | 0 ≤ cross2 u p} := by
  refine convexHull_min ?_ (convex_halfSpace_ge (determinant_linear u) 0)
  intro p hp
  simp only [mem_insert_iff, mem_singleton_iff] at hp
  rcases hp with rfl | rfl | rfl
  · simp [cross2]
  · exact hx
  · exact hy

theorem cross_neg_swap (u v : Plane) : cross2 (-u) v = cross2 v u := by
  simp only [cross2_apply, Complex.neg_re, Complex.neg_im]
  ring

/-- Both replacement triangles stay in the original angular sector. -/
theorem stays_in_sector {x w z p : Plane} (h0 : 0 ≤ cross2 x z)
    (hl : 0 ≤ cross2 x w) (hr : 0 ≤ cross2 w z)
    (hp : p ∈ triangle x w ∪ triangle w z) : 0 ≤ cross2 x p ∧ 0 ≤ cross2 p z := by
  have hz : 0 ≤ cross2 (-z) x := by
    simpa only [cross_neg_swap] using h0
  have hw : 0 ≤ cross2 (-z) w := by
    simpa only [cross_neg_swap] using hr
  have hz' : 0 ≤ cross2 (-z) z := by rw [cross_neg_swap, cross2_self]
  have hx : 0 ≤ cross2 x x := by rw [cross2_self]
  have result : 0 ≤ cross2 x p ∧ 0 ≤ cross2 (-z) p := by
    rcases hp with h | h
    · exact ⟨triangle_side hx hl h, triangle_side hz hw h⟩
    · exact ⟨triangle_side hl h0 h, triangle_side hw hz' h⟩
  exact ⟨result.1, by simpa only [cross_neg_swap] using result.2⟩

/-- One triangle lies on each side of the new ray. Their common part
    lies in the kernel of a nonzero linear form, so it has area zero. -/
theorem adjacent_disjoint {x w z : Plane} (hl : 0 < cross2 x w) (hr : 0 < cross2 w z) :
    AEDisjoint volume (triangle x w) (triangle w z) := by
  let L : Plane →ₗ[ℝ] ℝ := IsLinearMap.mk' (cross2 w) (determinant_linear w)
  have proper : LinearMap.ker L ≠ ⊤ := by
    intro h
    have hz : z ∈ LinearMap.ker L := by rw [h]; trivial
    change cross2 w z = 0 at hz
    exact hr.ne' hz
  have zero : volume (LinearMap.ker L : Set Plane) = 0 :=
    Measure.addHaar_submodule volume _ proper
  have incl : triangle x w ∩ triangle w z ⊆ (LinearMap.ker L : Set Plane) := by
    rintro p ⟨h1, h2⟩
    have h3 : 0 ≤ cross2 (-w) x := by rw [cross_neg_swap]; exact hl.le
    have h4 : 0 ≤ cross2 (-w) w := by rw [cross_neg_swap, cross2_self]
    have h5 : 0 ≤ cross2 w w := by rw [cross2_self]
    have hn : 0 ≤ cross2 (-w) p := triangle_side h3 h4 h1
    have hp : 0 ≤ cross2 w p := triangle_side h5 hr.le h2
    rw [cross_neg_swap, cross2_swap p w] at hn
    change cross2 w p = 0
    exact le_antisymm (neg_nonneg.mp hn) hp
  exact measure_mono_null incl zero

/-- Exact contribution of two adjacent bridge triangles, with containment. -/
theorem adjacent_area {K : Set Plane} (hK : Convex ℝ K) {x w z : Plane}
    (h0 : (0 : Plane) ∈ K) (hx : x ∈ K) (hw : w ∈ K) (hz : z ∈ K)
    (hl : 0 < cross2 x w) (hr : 0 < cross2 w z) :
    triangle x w ∪ triangle w z ⊆ K ∧
    volume (triangle x w ∪ triangle w z) =
      ENNReal.ofReal ((cross2 x w + cross2 w z) / 2) := by
  obtain ⟨s1,v1⟩ := triangle_in_cover hK h0 hx hw hl.le
  obtain ⟨s2,v2⟩ := triangle_in_cover hK h0 hw hz hr.le
  refine ⟨union_subset s1 s2, ?_⟩
  change volume (triangle x w) = _ at v1
  change volume (triangle w z) = _ at v2
  rw [measure_union₀ (triangle_measurable w z).nullMeasurableSet (adjacent_disjoint hl hr),
    v1, v2, add_div, ENNReal.ofReal_add (half_pos hl).le (half_pos hr).le]

/-- The signed correction formula gives the actual area used in this sector. -/
theorem clipped_sector {K : Set Plane} (hK : Convex ℝ K) {x y z : Plane}
    (h0 : (0 : Plane) ∈ K) (hx : x ∈ K) (hy : y ∈ K) (hz : z ∈ K)
    {a d b s f g : ℝ} (ha : 0 ≤ a) (hd : 0 ≤ d) (hb : 0 ≤ b) (hR : 0 < a + d + b)
    (hs : s ≤ cross2 x z) (hs' : 0 < s) (hf : f ≤ cross2 x y) (hg : g ≤ cross2 y z)
    (hl : 0 < d * f + b * s) (hr : 0 < d * g + a * s) :
    let w := bridgePoint x y z a d b
    let U := triangle x w ∪ triangle w z
    U ⊆ K ∧ (∀ p ∈ U, 0 ≤ cross2 x p ∧ 0 ≤ cross2 p z) ∧
    volume U = ENNReal.ofReal
      ((cross2 x z + d / (a + d + b) * (cross2 x y + cross2 y z - cross2 x z)) / 2) := by
  have hw := bridgePoint_mem hK hx hy hz ha hd hb hR
  obtain ⟨h1,h2⟩ := cross_bridge_pos ha hd hb hR hs hf hg hl hr
  obtain ⟨inside, area⟩ := adjacent_area hK h0 hx hw hz h1 h2
  refine ⟨inside, fun _ hp => stays_in_sector (hs'.le.trans hs) h1.le h2.le hp, ?_⟩
  have eq := bridge_doubleArea_delta x y z a d b hR.ne'
  rw [area, ← eq, add_comm (cross2 x z), sub_add_cancel]

end C13b.LowerWedges27

/-!
# Logical reduction for the 0.838850 calculation

The estimates below keep a single numerator and never compare decimal
approximations. The final implications expose the unproved geometric and
per-tree inputs. Neither an external verifier nor a byte string is evaluated
by these implications.
-/

open MeasureTheory Set
open scoped ENNReal

namespace C13b.Lower838850

open C13b.LowerRoots

noncomputable def dyadic (n : ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal ((n : ℝ) / (2 : ℝ) ^ 56)

abbrev numerator : ℕ := 60445512758990871

noncomputable def offsetBound : ℝ≥0∞ :=
  ENNReal.ofReal ((8390831 : ℝ) / 10000000)

/-- The strict 14-place decimal is obtained by division of the integer
    product minus one. The next decimal step is already too large. -/
theorem exact_rounding :
    2 ^ 56 = (72057594037927936 : ℕ) ∧
    numerator * 10 ^ 14 = 83885000000381 * 2 ^ 56 + 48245311549456384 ∧
    (numerator * 10 ^ 14 - 1) / 2 ^ 56 = 83885000000381 ∧
    numerator * 10 ^ 14 < 83885000000382 * 2 ^ 56 := by
  decide

theorem requested_strict :
    ENNReal.ofReal ((838850 : ℝ) / 1000000) <
      ENNReal.ofReal ((83885000000381 : ℝ) / 100000000000000) := by
  rw [ENNReal.ofReal_lt_ofReal_iff']
  norm_num

theorem decimal_strict :
    ENNReal.ofReal ((83885000000381 : ℝ) / 100000000000000) < dyadic numerator := by
  rw [dyadic, ENNReal.ofReal_lt_ofReal_iff']
  norm_num [numerator]

theorem offset_margin : dyadic numerator ≤ offsetBound := by
  apply ENNReal.ofReal_le_ofReal
  norm_num [numerator]

theorem dyadic_mono {n m : ℕ} (h : n ≤ m) : dyadic n ≤ dyadic m := by
  apply ENNReal.ofReal_le_ofReal
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr h) (by norm_num)

/-- A pose can contain six or seven placements. The projection base forgets
    auxiliary placements. Each link preserves the projected pose. -/
inductive Cert {X P : Type} (v : ℝ≥0∞) (feasible : P → Prop)
    (base : P → X) (regions : Fin 55 → Set X) (i : Fin 55) : Set P → Prop
  | area {B : Set P} (n : ℕ) (hn : numerator ≤ n)
      (bound : ∀ p ∈ B, feasible p → dyadic n ≤ v) :
      Cert v feasible base regions i B
  | offset {B : Set P} (bound : ∀ p ∈ B, feasible p → offsetBound ≤ v) :
      Cert v feasible base regions i B
  | link {B : Set P} (j : Fin 55) (higher : i < j)
      (valid : ∀ p ∈ B, base p ∈ regions j) :
      Cert v feasible base regions i B
  | split {B L R : Set P} (cover : B ⊆ L ∪ R)
      (left : Cert v feasible base regions i L) (right : Cert v feasible base regions i R) :
      Cert v feasible base regions i B
  | extend {B C : Set P}
      (liftPose : ∀ p ∈ B, feasible p → ∃ q ∈ C, feasible q ∧ base q = base p)
      (child : Cert v feasible base regions i C) : Cert v feasible base regions i B

theorem Cert.descend {X P : Type} {v : ℝ≥0∞} {feasible : P → Prop}
    {base : P → X} {regions : Fin 55 → Set X} {i : Fin 55} {B : Set P}
    (c : Cert v feasible base regions i B) :
    ∀ p ∈ B, feasible p → dyadic numerator ≤ v ∨ ∃ j, i < j ∧ base p ∈ regions j := by
  induction c with
  | area n hn bound =>
      intro p hp hf
      exact Or.inl ((dyadic_mono hn).trans (bound p hp hf))
  | offset bound =>
      intro p hp hf
      exact Or.inl (offset_margin.trans (bound p hp hf))
  | link j higher valid =>
      intro p hp _
      exact Or.inr ⟨j, higher, valid p hp⟩
  | split cover _ _ ihl ihr =>
      intro p hp hf
      rcases cover hp with h | h
      · exact ihl p h hf
      · exact ihr p h hf
  | extend liftPose _ ih =>
      intro p hp hf
      obtain ⟨q, hq, hfeas, eq⟩ := liftPose p hp hf
      simpa only [eq] using ih q hq hfeas

/-- For a fixed common pose use the highest indexed region containing it.
    No forward link out of that region is possible. -/
theorem assemble {X P : Type} {v : ℝ≥0∞} {feasible : P → Prop}
    {base : P → X} {regions : Fin 55 → Set X} {boxes : Fin 55 → Set P}
    (x : X) (root : ∃ i : Fin 55, i.val < 12 ∧ x ∈ regions i)
    (choose : ∀ i, x ∈ regions i → ∃ p ∈ boxes i, feasible p ∧ base p = x)
    (trees : ∀ i, Cert v feasible base regions i (boxes i)) :
    dyadic numerator ≤ v := by
  classical
  let hits := Finset.univ.filter fun i : Fin 55 => x ∈ regions i
  obtain ⟨r, _, hr⟩ := root
  have nonempty : hits.Nonempty := ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr⟩⟩
  let i := hits.max' nonempty
  have hi : i ∈ hits := hits.max'_mem nonempty
  obtain ⟨p, hb, hf, heq⟩ := choose i (Finset.mem_filter.mp hi).2
  rcases (trees i).descend p hb hf with h | ⟨j, hj, hx⟩
  · exact h
  · rw [heq] at hx
    have hj' : j ∈ hits := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩
    exact (not_lt_of_ge (show j ≤ i from hits.le_max' j hj') hj).elim

/-- Product coverage includes the diagonal used by repeated placements. -/
theorem reuse_diagonal {X Y : Type} (B : Set X) (J : Set Y) (proj : X → Y)
    (inBox : ∀ x ∈ B, proj x ∈ J) (good : X × Y → Prop)
    (allPairs : ∀ p ∈ B ×ˢ J, good p) :
    ∀ x ∈ B, good (x, proj x) := by
  intro x hx
  exact allPairs (x, proj x) ⟨hx, inBox x hx⟩

/-- Interpret a single integer test on a positively weighted doubled area.
    Here m is its nonnegative integer minimum and d includes the total weight
    and the square of the common coordinate scale. -/
theorem signed_row_bound {m d : ℕ} (hd : 0 < d)
    (h : numerator ≤ (m * 2 ^ 55) / d) :
    dyadic numerator ≤ ENNReal.ofReal ((m : ℝ) / (2 * (d : ℝ))) := by
  have hprod := (Nat.le_div_iff_mul_le hd).mp h
  have hr : (numerator : ℝ) * (d : ℝ) ≤ (m : ℝ) * 2 ^ 55 := by
    exact_mod_cast hprod
  have hd' : 0 < (d : ℝ) := Nat.cast_pos.mpr hd
  unfold dyadic
  apply ENNReal.ofReal_le_ofReal
  rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 2 ^ 56) (by positivity : 0 < 2 * (d : ℝ))]
  linarith only [hr]

theorem Cert.of_signed_row {X P : Type} {v : ℝ≥0∞} {feasible : P → Prop}
    {base : P → X} {regions : Fin 55 → Set X} {i : Fin 55} {B : Set P}
    {m d : ℕ} (hd : 0 < d) (test : numerator ≤ (m * 2 ^ 55) / d)
    (paid : ∀ p ∈ B, feasible p → ENNReal.ofReal ((m : ℝ) / (2 * (d : ℝ))) ≤ v) :
    Cert v feasible base regions i B :=
  .area numerator le_rfl fun p hp hf => (signed_row_bound hd test).trans (paid p hp hf)

/-- The four common placements determine the eight base coordinates. A
    simultaneous placement fixes one optional triple per trial, so any
    block can use the two slots in its directory entry. -/
structure Pose where
  offset : Plane
  rest : Fin 6 → ℝ
  extra : Fin 24 → Fin 3 → ℝ

noncomputable def projection (p : Pose) : Common := normalized p.offset p.rest

def tripleOK (u : Fin 3 → ℝ) : Prop := ∀ k, 0 ≤ u k ∧ u k ≤ 1

def cell (i : Fin 55) : Set Pose :=
  {p | projection p ∈ region i ∧ tripleOK (p.extra (entry i).leftSlot) ∧
    tripleOK (p.extra (entry i).rightSlot)}

/-- Outstanding data for a fixed cover. The base cover and the availability
    of each block's two extra triples are derived below. -/
structure LocalData (K : Set Plane) where
  actual : Pose
  closeOffset : ‖actual.offset‖ ≤ 1441 / 20000
  boundedCommon : unitSix actual.rest
  boundedExtra : ∀ j, tripleOK (actual.extra j)
  feasible : Pose → Prop
  realized : feasible actual
  trees : ∀ i, Cert (volume K) feasible projection region i (cell i)

theorem LocalData.lower {K : Set Plane} (d : LocalData K) :
    dyadic numerator ≤ volume K := by
  have root := physical_cover d.actual.offset d.actual.rest d.closeOffset d.boundedCommon
  have available : ∀ i, projection d.actual ∈ region i →
      ∃ p ∈ cell i, d.feasible p ∧ projection p = projection d.actual := by
    intro i hi
    exact ⟨d.actual, ⟨hi, d.boundedExtra _, d.boundedExtra _⟩, d.realized, rfl⟩
  exact assemble (projection d.actual) root available d.trees

/-- This formulation uses extended diameter for arbitrary sets, including
    empty and unbounded ones. It does not import an upper-bound theorem. -/
theorem diameter_iff (S : Set Plane) :
    HasUnitDiameter S ↔ Metric.ediam S ≤ 1 := by
  rw [← ENNReal.ofReal_one, Metric.ediam_le_iff]
  simp only [HasUnitDiameter, edist_le_ofReal (by norm_num : (0 : ℝ) ≤ 1)]

noncomputable def originalConstant : ℝ≥0∞ :=
  sInf {a : ℝ≥0∞ | ∃ K : Set ℂ,
    (Convex ℝ K ∧ ∀ S : Set ℂ, Metric.ediam S ≤ 1 →
      ∃ g : ℂ ≃ᵢ ℂ, g '' S ⊆ K) ∧ volume K = a}

theorem original_eq : originalConstant = lebesgueUniversalCoverConst := by
  unfold originalConstant lebesgueUniversalCoverConst coverAreas
  simp only [IsConvexUniversalCover, IsUniversalCover, Covers, diameter_iff]

/-- Unresolved geometric normalization, offset exclusion and actual
    certificate construction. This is a proposition, not a global instance. -/
def GeometryAndTrees (tests : Fin 24 → Set Plane) : Prop :=
  ∀ K : Set Plane, Convex ℝ K → volume K < offsetBound →
    ∀ g : Fin 24 → (Plane ≃ᵢ Plane), (∀ j, g j '' (tests j) ⊆ K) → Nonempty (LocalData K)

theorem bound_of_placements (tests : Fin 24 → Set Plane)
    (geometry : GeometryAndTrees tests) (K : Set Plane) (hK : Convex ℝ K)
    (placed : ∀ j, ∃ g : Plane ≃ᵢ Plane, g '' tests j ⊆ K) :
    dyadic numerator ≤ volume K := by
  rcases lt_or_ge (volume K) offsetBound with h | h
  · obtain ⟨g, hg⟩ := Classical.axiomOfChoice placed
    obtain ⟨d⟩ := geometry K hK h g hg
    exact d.lower
  · exact offset_margin.trans h

theorem conditional_bound (tests : Fin 24 → Set Plane)
    (admissible : ∀ j, HasUnitDiameter (tests j)) (geometry : GeometryAndTrees tests) :
    dyadic numerator ≤ lebesgueUniversalCoverConst := by
  unfold lebesgueUniversalCoverConst
  apply le_sInf
  rintro _ ⟨K, ⟨convex, universal⟩, rfl⟩
  exact bound_of_placements tests geometry K convex fun j => universal (tests j) (admissible j)

theorem strict_of_dyadic (h : dyadic numerator ≤ lebesgueUniversalCoverConst) :
    ENNReal.ofReal ((83885000000381 : ℝ) / 100000000000000) < lebesgueUniversalCoverConst :=
  decimal_strict.trans_le h

/-- The precise conditional result with no abbreviated numerical expression. -/
theorem from_ediam (tests : Fin 24 → Set ℂ)
    (admissible : ∀ j, Metric.ediam (tests j) ≤ 1)
    (geometry : GeometryAndTrees tests) :
    ENNReal.ofReal ((60445512758990871 : ℝ) / (2 : ℝ) ^ 56) ≤ originalConstant ∧
    ENNReal.ofReal (0.83885000000381 : ℝ) < originalConstant := by
  rw [original_eq]
  have h := conditional_bound tests (fun j => (diameter_iff _).mpr (admissible j)) geometry
  have dec : (0.83885000000381 : ℝ) = (83885000000381 : ℝ) / 100000000000000 := by
    norm_num
  rw [dec]
  constructor
  · simpa only [dyadic, numerator, Nat.cast_ofNat] using h
  · exact strict_of_dyadic h

end C13b.Lower838850

#print axioms C13b.LowerBridge27.bridgePoint_mem
#print axioms C13b.LowerBridge27.cross_bridge_left
#print axioms C13b.LowerBridge27.cross_bridge_right
#print axioms C13b.LowerBridge27.cross_bridge_pos
#print axioms C13b.LowerBridge27.bridge_doubleArea_delta
#print axioms C13b.LowerBridge27.clippingWeight_spec
#print axioms C13b.minimizingSign_isSign
#print axioms C13b.affine_le_of_coefficient_dominance
#print axioms C13b.affine_le_of_sum_abs_le
#print axioms C13b.exists_sign_vertex_le
#print axioms C13b.LowerPieces27.subset_unitHull
#print axioms C13b.LowerPieces27.unitHull_diameter
#print axioms C13b.LowerPieces27.arc_membership
#print axioms C13b.LowerPieces27.triangle_in_cover
#print axioms C13b.LowerPieces27.pieces_bound
#print axioms C13b.LowerPieces27.weighted_bound
#print axioms C13b.LowerWedges27.arc_in_unitHull
#print axioms C13b.LowerWedges27.triangle_measurable
#print axioms C13b.LowerWedges27.determinant_linear
#print axioms C13b.LowerWedges27.triangle_side
#print axioms C13b.LowerWedges27.cross_neg_swap
#print axioms C13b.LowerWedges27.stays_in_sector
#print axioms C13b.LowerWedges27.adjacent_disjoint
#print axioms C13b.LowerWedges27.adjacent_area
#print axioms C13b.LowerWedges27.clipped_sector
#print axioms C13b.Lower838850.requested_strict
#print axioms C13b.Lower838850.decimal_strict
#print axioms C13b.Lower838850.offset_margin
#print axioms C13b.Lower838850.dyadic_mono
#print axioms C13b.Lower838850.Cert.descend
#print axioms C13b.Lower838850.assemble
#print axioms C13b.Lower838850.reuse_diagonal
#print axioms C13b.Lower838850.exact_rounding
#print axioms C13b.Lower838850.signed_row_bound
#print axioms C13b.Lower838850.Cert.of_signed_row
#print axioms C13b.Lower838850.LocalData.lower
#print axioms C13b.Lower838850.diameter_iff
#print axioms C13b.Lower838850.original_eq
#print axioms C13b.Lower838850.bound_of_placements
#print axioms C13b.Lower838850.conditional_bound
#print axioms C13b.Lower838850.strict_of_dyadic
#print axioms C13b.Lower838850.from_ediam
#print C13b.Lower838850.GeometryAndTrees
#print C13b.Lower838850.LocalData
#print C13b.Lower838850.originalConstant
#check C13b.Lower838850.from_ediam
