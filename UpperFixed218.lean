import UpperAnchors
import UpperCertificate218

/-! The endpoint conditions are consequences of the actual tables, their prescribed
rounding, and the contact parameter a. Only placement and rounding remain. -/

open C13b UpperArea MeasureTheory
open scoped ENNReal

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192

namespace UpperPlacement

theorem compact_block {r : UpperArea.Line} (h : r ∈ compactPart000B09) :
    row r ∈ table UpperArea.compact := by
  refine ⟨r, ?_, rfl⟩
  unfold UpperArea.compact compactPart000
  exact List.mem_append.mpr (.inr (List.mem_append.mpr (.inr (List.mem_append.mpr (.inl h)))))

theorem dense_block {r : UpperArea.Line} (h : r ∈ densePart026B07) :
    row r ∈ table UpperArea.dense := by
  have hpart : r ∈ densePart026 := by
    unfold densePart026
    apply List.mem_append.mpr
    left
    apply List.mem_append.mpr
    right
    apply List.mem_append.mpr
    right
    exact List.mem_append.mpr (.inr h)
  refine ⟨r, ?_, rfl⟩
  unfold UpperArea.dense
  apply List.mem_append.mpr
  right
  apply List.mem_append.mpr
  right
  apply List.mem_append.mpr
  left
  apply List.mem_append.mpr
  right
  exact List.mem_append.mpr (.inr hpart)

theorem anchors_compact :
    row oldI ∈ table UpperArea.compact ∧ row newI ∈ table UpperArea.compact :=
  ⟨compact_block (by decide +kernel), compact_block (by decide +kernel)⟩

theorem anchors_dense :
    row oldI ∈ table UpperArea.dense ∧ row newI ∈ table UpperArea.dense :=
  ⟨dense_block (by decide +kernel), dense_block (by decide +kernel)⟩

theorem actual_compact {n U : Plane} {kept : Set Facet}
    (hp : Placement (actual n U) kept)
    (hr : Rounding (actual n U) kept (table UpperArea.compact)) :
    sInf Areas < ENNReal.ofReal (0.84407416471579134975 : ℝ) :=
  fixed_bound hp hr anchors_compact.1 anchors_compact.2 compact_volume.2

theorem actual_dense {n U : Plane} {kept : Set Facet}
    (hp : Placement (actual n U) kept)
    (hr : Rounding (actual n U) kept (table UpperArea.dense)) :
    sInf {a : ℝ≥0∞ | ∃ K : Set ℂ, Convex ℝ K ∧
      (∀ S : Set ℂ, Metric.ediam S ≤ 1 → ∃ g : ℂ ≃ᵢ ℂ, g '' S ⊆ K) ∧ volume K = a}
      < ENNReal.ofReal (0.84407416185983639547 : ℝ) :=
  fixed_bound hp hr anchors_dense.1 anchors_dense.2 dense_volume.2

end UpperPlacement

#check UpperPlacement.actual_compact
#check UpperPlacement.actual_dense
#print axioms UpperPlacement.anchors_compact
#print axioms UpperPlacement.anchors_dense
#print axioms UpperPlacement.actual_compact
#print axioms UpperPlacement.actual_dense
