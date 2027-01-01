import UpperBound218
import UpperArea

/-!
The concrete 746- and 30,764-row tables. The convexity and area conclusions
are independent of the placement problem. The universal-cover conclusions
below state their remaining geometric hypotheses explicitly.
-/

open MeasureTheory C13b
open scoped ENNReal

set_option autoImplicit false

namespace UpperPlacement

theorem compact_volume :
    Convex ℝ (polygon UpperArea.compact) ∧
    volume (polygon UpperArea.compact) < ENNReal.ofReal (0.84407416471579134975 : ℝ) := by
  have hlen : 2 ≤ UpperArea.compact.length :=
    (by decide : 2 ≤ 746).trans_eq UpperArea.compact_certificate.1.symm
  refine ⟨convex_poly _, polygon_volume_lt hlen UpperArea.compact_certificate.2.1
    (by norm_num) ?_⟩
  have h : (UpperArea.shoelace UpperArea.compact : ℝ) <
      (((84407416471579134975 : Rat) / 100000000000000000000 : Rat) : ℝ) :=
    Rat.cast_lt.mpr UpperArea.compact_lt
  exact h.trans_eq (by norm_num)

theorem dense_volume :
    Convex ℝ (polygon UpperArea.dense) ∧
    volume (polygon UpperArea.dense) < ENNReal.ofReal (0.84407416185983639547 : ℝ) := by
  have hlen : 2 ≤ UpperArea.dense.length :=
    (by decide : 2 ≤ 30764).trans_eq UpperArea.dense_certificate.1.symm
  refine ⟨convex_poly _, polygon_volume_lt hlen UpperArea.dense_certificate.2.1
    (by norm_num) ?_⟩
  have h : (UpperArea.shoelace UpperArea.dense : ℝ) <
      (((84407416185983639547 : Rat) / 100000000000000000000 : Rat) : ℝ) :=
    Rat.cast_lt.mpr UpperArea.dense_lt
  exact h.trans_eq (by norm_num)

/-- Direct entry point for a proof about all supporting half-planes of the dense
table, using just one isometry for each constant-width body. -/
theorem conditional_dense_of_supports
    (h : ∀ M : Set Plane, WidthOne M → ∃ g : Plane ≃ᵢ Plane,
      ∀ r ∈ table UpperArea.dense, r.holds (g '' M)) :
    sInf {a : ℝ≥0∞ | ∃ K : Set ℂ, Convex ℝ K ∧
      (∀ S : Set ℂ, Metric.ediam S ≤ 1 → ∃ g : ℂ ≃ᵢ ℂ, g '' S ⊆ K) ∧ volume K = a}
      < ENNReal.ofReal (0.84407416185983639547 : ℝ) := by
  refine lt_of_le_of_lt ?_ dense_volume.2
  exact csInf_le (OrderBot.bddBelow _)
    ⟨polygon UpperArea.dense, dense_volume.1,
      cover_of_rows (rows := table UpperArea.dense) (fun M hm => h M (width_of_orbiform hm)), rfl⟩

theorem conditional_compact {P : Params} {kept : Set Facet}
    (hc : Endpoints P) (hp : Placement P kept)
    (hr : Rounding P kept (table UpperArea.compact)) :
    sInf Areas < ENNReal.ofReal (0.84407416471579134975 : ℝ) :=
  conditional_bound hc hp hr compact_volume.2

theorem conditional_dense {P : Params} {kept : Set Facet}
    (hc : Endpoints P) (hp : Placement P kept)
    (hr : Rounding P kept (table UpperArea.dense)) :
    sInf {a : ℝ≥0∞ | ∃ K : Set ℂ, Convex ℝ K ∧
      (∀ S : Set ℂ, Metric.ediam S ≤ 1 → ∃ g : ℂ ≃ᵢ ℂ, g '' S ⊆ K) ∧ volume K = a}
      < ENNReal.ofReal (0.84407416185983639547 : ℝ) :=
  conditional_218_ediam hc hp hr dense_volume.2

end UpperPlacement

#check UpperPlacement.compact_volume
#check UpperPlacement.dense_volume
#check UpperPlacement.conditional_dense_of_supports
#check UpperPlacement.conditional_compact
#check UpperPlacement.conditional_dense
#print axioms UpperPlacement.compact_volume
#print axioms UpperPlacement.dense_volume
#print axioms UpperPlacement.conditional_dense_of_supports
#print axioms UpperPlacement.conditional_compact
#print axioms UpperPlacement.conditional_dense
