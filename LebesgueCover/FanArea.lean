module

public import LebesgueCover.Defs
public import Mathlib.Analysis.Convex.Topology

/-!
## Exact area of a fan of triangles

Normalize each supporting linear form to take value one on its edge.
On the triangle over that edge the form dominates every other form.
Thus the intersection of two triangles lies in the kernel of the
difference of their distinct forms. This yields equality of areas.
-/

@[expose] public section

open MeasureTheory Set Complex
open scoped ENNReal

namespace C13b

set_option maxHeartbeats 900000

noncomputable def fanNormal (a b : Plane) : Plane :=
  ⟨(b.im - a.im) / cross2 a b, (a.re - b.re) / cross2 a b⟩

lemma fanNormal_eq (a b z : Plane) (hp : 0 < cross2 a b) :
    dot2 (fanNormal a b) z = 1 - cross2 (b - a) (z - a) / cross2 a b := by
  simp only [fanNormal, dot2_apply]
  field_simp [hp.ne']
  simp only [cross2_apply, Complex.sub_re, Complex.sub_im]
  ring

lemma fanNormal_le (a b z : Plane) (hp : 0 < cross2 a b)
    (hz : 0 ≤ cross2 (b - a) (z - a)) : dot2 (fanNormal a b) z ≤ 1 := by
  rw [fanNormal_eq a b z hp]
  exact sub_le_self _ (div_nonneg hz hp.le)

private lemma fan_dom (a b u : Plane) (hp : 0 < cross2 a b)
    (ha : dot2 u a ≤ 1) (hb : dot2 u b ≤ 1) :
    convexHull ℝ ({0, a, b} : Set Plane) ⊆
      {z : Plane | dot2 u z ≤ dot2 (fanNormal a b) z} := by
  apply convexHull_min
  · simp only [insert_subset_iff, singleton_subset_iff, mem_ofPred_eq]
    refine ⟨by simp,?_,?_⟩
    · rw [fanNormal_eq a b a hp, sub_self]
      simpa using ha
    · rw [fanNormal_eq a b b hp, cross2_self, zero_div, sub_zero]
      exact hb
  · intro x hx y hy s t hs ht _
    change dot2 u x ≤ dot2 (fanNormal a b) x at hx
    change dot2 u y ≤ dot2 (fanNormal a b) y at hy
    change dot2 u (s • x + t • y) ≤ dot2 (fanNormal a b) (s • x + t • y)
    simp only [dot2_add_right, dot2_smul_right]
    exact add_le_add (mul_le_mul_of_nonneg_left hx hs) (mul_le_mul_of_nonneg_left hy ht)

private lemma dot2_zero_volume (u : Plane) (hu : u ≠ 0) :
    volume {z : Plane | dot2 u z = 0} = 0 := by
  let L : Plane →ₗ[ℝ] ℝ :=
    { toFun := dot2 u
      map_add' := dot2_add_right u
      map_smul' := fun s x => by
        simp only [dot2_smul_right, RingHom.id_apply, smul_eq_mul] }
  change volume (LinearMap.ker L : Set Plane) = 0
  apply Measure.addHaar_submodule
  intro hall
  have hm : u ∈ LinearMap.ker L := by rw [hall]; trivial
  change dot2 u u = 0 at hm
  rw [dot2_self] at hm
  exact (pow_ne_zero 2 (norm_ne_zero_iff.mpr hu)) hm

theorem volume_fan_eq {ι : Type} [Fintype ι] (a b : ι → Plane) (K : Set Plane)
    (hfan : K = ⋃ i, convexHull ℝ ({0, a i, b i} : Set Plane))
    (ha : ∀ i, a i ∈ K) (hb : ∀ i, b i ∈ K)
    (hpos : ∀ i, 0 < cross2 (a i) (b i))
    (hsupp : ∀ i, ∀ z ∈ K, 0 ≤ cross2 (b i - a i) (z - a i))
    (hinj : Function.Injective fun i => fanNormal (a i) (b i)) :
    volume K = ENNReal.ofReal (∑ i, cross2 (a i) (b i) / 2) := by
  let T := fun i => convexHull ℝ ({0, a i, b i} : Set Plane)
  let u := fun i => fanNormal (a i) (b i)
  have hd : ∀ i j, ∀ z ∈ T i, dot2 (u j) z ≤ dot2 (u i) z :=
    fun i j => fan_dom (a i) (b i) (u j) (hpos i)
      (fanNormal_le _ _ _ (hpos j) (hsupp j _ (ha i)))
      (fanNormal_le _ _ _ (hpos j) (hsupp j _ (hb i)))
  have hdj : Pairwise (fun i j => AEDisjoint volume (T i) (T j)) := by
    intro i j hij
    have hne : u i - u j ≠ 0 := sub_ne_zero.mpr (hinj.ne hij)
    refine measure_mono_null ?_ (dot2_zero_volume _ hne)
    rintro z ⟨hzi,hzj⟩
    change dot2 (u i - u j) z = 0
    rw [dot2_sub_left, sub_eq_zero]
    exact le_antisymm (hd j i z hzj) (hd i j z hzi)
  have hm : ∀ i, NullMeasurableSet (T i) volume := by
    intro i
    have hf : ({0, a i, b i} : Set Plane).Finite := by simp
    exact (hf.isCompact_convexHull ℝ).measurableSet.nullMeasurableSet
  rw [hfan, measure_iUnion₀ hdj hm, tsum_fintype,
    ENNReal.ofReal_sum_of_nonneg (fun i _ => div_nonneg (hpos i).le (by norm_num))]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact (volume_triangle_zero (a i) (b i)).trans (by rw [abs_of_pos (hpos i)])

end C13b
