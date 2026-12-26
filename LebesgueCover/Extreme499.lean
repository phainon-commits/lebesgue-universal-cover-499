module

public import LebesgueCover.Witness499
public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.Data.Set.Card

/-!
## Counting the extreme points

Two distinct normalized supporting lines at a vertex uniquely determine it.
If that vertex is an interior convex combination, both endpoints saturate
both inequalities and must therefore equal the vertex.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace C13b

set_option maxHeartbeats 1200000

private lemma support_intersection_unique {u v x z : Plane} (huv : u ≠ v)
    (hux : dot2 u x = 1) (hvx : dot2 v x = 1)
    (huz : dot2 u z = 1) (hvz : dot2 v z = 1) : x = z := by
  simp only [dot2_apply] at hux hvx huz hvz
  have hd : u.re * v.im - u.im * v.re ≠ 0 := by
    intro h
    apply huv
    apply Complex.ext
    · linear_combination v.re * hux - u.re * hvx + x.im * h
    · linear_combination v.im * hux - u.im * hvx - x.re * h
  apply Complex.ext
  · have hh : (u.re * v.im - u.im * v.re) * (x.re - z.re) = 0 := by
      linear_combination v.im * hux - u.im * hvx - v.im * huz + u.im * hvz
    exact sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left hd)
  · have hh : (u.re * v.im - u.im * v.re) * (x.im - z.im) = 0 := by
      linear_combination u.re * hvx - v.re * hux - u.re * hvz + v.re * huz
    exact sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left hd)

private lemma support_endpoint {x y z : Plane} (hx : x ∈ exactPolySet planes499)
    (hy : y ∈ exactPolySet planes499) (hz : z ∈ openSegment ℝ x y)
    (k : Fin 499) (hk : dot2 (normal499 k) z = 1) : dot2 (normal499 k) x = 1 := by
  obtain ⟨a,b,ha,hb,hab,he⟩ := hz
  rw [← he, dot2_add_right, dot2_smul_right, dot2_smul_right] at hk
  refine le_antisymm (normal499_le k x hx) ?_
  by_contra hn
  have h1 := mul_lt_mul_of_pos_left (lt_of_not_ge hn) ha
  have h2 := mul_le_mul_of_nonneg_left (normal499_le k y hy) hb.le
  linarith only [h1,h2,hab,hk]

theorem vertexAt499_extreme (i : Fin 499) :
    vertexAt499 i ∈ (exactPolySet planes499).extremePoints ℝ := by
  let j : Fin 499 := ⟨(i.val + 498) % 499, Nat.mod_lt _ (by decide)⟩
  have hj : next499 j = i := by
    apply Fin.ext
    change ((i.val + 498) % 499 + 1) % 499 = i.val
    omega
  have hij : i ≠ j := by
    intro he
    have hh := congrArg Fin.val he
    change i.val = (i.val + 498) % 499 at hh
    omega
  have hi := (normal499_incident i).1
  have hk := (normal499_incident j).2
  rw [hj] at hk
  refine mem_extremePoints_iff_left.mpr ⟨vertexAt499_in_polygon i, ?_⟩
  intro x hx y hy hxy
  exact support_intersection_unique (normal499_injective.ne hij)
    (support_endpoint hx hy hxy i hi) (support_endpoint hx hy hxy j hk) hi hk

theorem polygon499_extremePoints :
    (exactPolySet planes499).extremePoints ℝ = Set.range vertexAt499 := by
  apply Set.Subset.antisymm
  · rw [hull499_eq]
    intro z hz
    obtain ⟨v,hv,rfl⟩ := extremePoints_convexHull_subset hz
    obtain ⟨n,hn,rfl⟩ := List.mem_iff_getElem.mp (show v ∈ vertices499 from hv)
    exact ⟨⟨n, by rw [← vertices499_length]; exact hn⟩,rfl⟩
  · rintro _ ⟨i,rfl⟩
    exact vertexAt499_extreme i

theorem polygon499_ncard :
    ((exactPolySet planes499).extremePoints ℝ).ncard = 499 := by
  rw [polygon499_extremePoints, Set.ncard_range_of_injective vertexAt499_injective]
  simp

/-- The original integer list, its extreme points, the universal property and
the exact area in one statement. -/
theorem polygon499_full :
    let K := convexHull ℝ (point499 '' {v | v ∈ vertices499})
    K = exactPolySet planes499 ∧ vertices499.length = 499 ∧
    (K.extremePoints ℝ).ncard = 499 ∧ IsCompact K ∧ Convex ℝ K ∧
    (∀ S : Set ℂ, Metric.ediam S ≤ 1 → ∃ g : ℂ ≃ᵢ ℂ, g '' S ⊆ K) ∧
    volume K = ENNReal.ofReal (1688161979569082894672789 / 2000000000000000000000000 : ℝ) ∧
    volume K < ENNReal.ofReal (0.84408099 : ℝ) := by
  have hc : IsCompact (exactPolySet planes499) := by
    rw [hull499_eq]
    exact (vertices499.finite_toSet.image point499).isCompact_convexHull ℝ
  dsimp only
  rw [← hull499_eq]
  exact ⟨rfl,vertices499_length,polygon499_ncard,hc,polygon499_ediam.1,
    polygon499_ediam.2.1,area499_exact,polygon499_ediam.2.2⟩

end C13b
