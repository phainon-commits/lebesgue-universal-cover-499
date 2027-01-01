import UpperGRounding
import UpperFixed218

/-!
# The 21 retained G rows and the redundant endpoint

The real theorem and its rounding verification use all 22 prices. This file
checks the 21 retained integer rows in the actual two tables. It proves that
inserting the last integer row would leave each polygon unchanged.
-/

open C13b UpperArea MeasureTheory
open scoped ENNReal

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

namespace UpperPlacement

theorem g_blocks : ∀ i : Fin 22, i.val < 21 →
    gRow i ∈ compactPart000B09 ∧ gRow i ∈ densePart026B07 := by
  decide +kernel

theorem g_members (i : Fin 22) (hi : i.val < 21) :
    row (gRow i) ∈ table UpperArea.compact ∧ row (gRow i) ∈ table UpperArea.dense :=
  ⟨compact_block (g_blocks i hi).1, dense_block (g_blocks i hi).2⟩

theorem between_point {q v u : Facet} {z : Plane} (hq : q.admits z) (hv : v.admits z)
    (hd : 0 < cross2 v.n q.n)
    (ha : 0 ≤ cross2 v.n u.n) (hb : 0 ≤ cross2 u.n q.n)
    (hoff : cross2 v.n u.n * q.h + cross2 u.n q.n * v.h ≤ cross2 v.n q.n * u.h) :
    u.admits z := by
  change dot2 u.n z ≤ u.h
  apply le_of_mul_le_mul_left _ hd
  calc
    _ = cross2 v.n u.n * dot2 q.n z + cross2 u.n q.n * dot2 v.n z := by
      simp only [cross2_apply,dot2_apply]
      ring
    _ ≤ _ := (add_le_add (mul_le_mul_of_nonneg_left hq ha)
      (mul_le_mul_of_nonneg_left hv hb)).trans hoff

/-- Index 20 is i=199 and index 21 is i=200. -/
theorem last_redundant {z : Plane} (hq : (row (gRow 20)).admits z)
    (hv : (row newI).admits z) : (row (gRow 21)).admits z := by
  have hq' : gRow 20 =
      ⟨-41134925337598309403129030,91147780650272624239031827,51572261177295420308934183⟩ := rfl
  have hu' : gRow 21 =
      ⟨-41089117817486611269086760,91168439698070429897759172,51580563593461860803338580⟩ := rfl
  rw [hq'] at hq
  rw [hu']
  apply between_point hq hv <;> norm_num [row,newI,cross2_apply]

theorem insert_last {rows : Set Facet} (hq : row (gRow 20) ∈ rows) (hv : row newI ∈ rows) :
    poly (insert (row (gRow 21)) rows) = poly rows := by
  apply Set.Subset.antisymm
  · intro z hz r hr
    exact hz r (Set.mem_insert_of_mem _ hr)
  · intro z hz r hr
    rcases Set.mem_insert_iff.mp hr with rfl | hr'
    · exact last_redundant (hz _ hq) (hz _ hv)
    · exact hz r hr'

theorem compact_last :
    poly (insert (row (gRow 21)) (table UpperArea.compact)) = polygon UpperArea.compact :=
  insert_last (g_members 20 (by decide)).1 anchors_compact.2

theorem dense_last :
    poly (insert (row (gRow 21)) (table UpperArea.dense)) = polygon UpperArea.dense :=
  insert_last (g_members 20 (by decide)).2 anchors_dense.2

theorem compact_after_G {n U : Plane} {kept : Set Facet}
    (hp : Placement (actual n U) kept)
    (hr : Remaining (actual n U) kept (table UpperArea.compact)) :
    sInf Areas < ENNReal.ofReal (0.84407416471579134975 : ℝ) :=
  actual_compact hp (complete_rounding hr)

theorem dense_after_G {n U : Plane} {kept : Set Facet}
    (hp : Placement (actual n U) kept)
    (hr : Remaining (actual n U) kept (table UpperArea.dense)) :
    sInf {a : ℝ≥0∞ | ∃ K : Set ℂ, Convex ℝ K ∧
      (∀ S : Set ℂ, Metric.ediam S ≤ 1 → ∃ g : ℂ ≃ᵢ ℂ, g '' S ⊆ K) ∧ volume K = a}
      < ENNReal.ofReal (0.84407416185983639547 : ℝ) :=
  actual_dense hp (complete_rounding hr)

end UpperPlacement

#check UpperPlacement.dense_after_G
#print axioms UpperPlacement.g_members
#print axioms UpperPlacement.compact_last
#print axioms UpperPlacement.dense_last
#print axioms UpperPlacement.compact_after_G
#print axioms UpperPlacement.dense_after_G
