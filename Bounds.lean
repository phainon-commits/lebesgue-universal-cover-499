import LowerPoses
import UpperG218

/-!
# A common definition for the two conditional bounds

The lower placement quantifier permits a different isometry for each of
the 24 tests. The upper placement quantifier uses a single isometry for
all supporting rows of a given body. The width comparison below concerns
the real numerical endpoints.
-/

open MeasureTheory C13b UpperPlacement
open scoped ENNReal
set_option autoImplicit false

namespace Bounds

/-- Both reductions use all test sets of extended diameter at most one. -/
theorem same_constant : sInf UpperPlacement.Areas = C13b.lebesgueUniversalCoverConst := by
  rw [← C13b.Lower838850.original_eq]
  unfold UpperPlacement.Areas C13b.Lower838850.originalConstant
  simp only [and_assoc]

theorem decimal_lower :
    (0.83885000000381 : ℝ) < 60445512758990871 / (2 : ℝ) ^ 56 := by
  norm_num

theorem width_exact :
    (0.84407416185983639547 : ℝ) - 60445512758990871 / (2 : ℝ) ^ 56 =
      35900166912984436175748344217 / 6871947673600000000000000000000 := by
  norm_num

theorem width_lt :
    (0.84407416185983639547 : ℝ) - 60445512758990871 / (2 : ℝ) ^ 56 <
      0.00522416185602 := by
  rw [width_exact]
  norm_num

/-- The same interval for either formulation of the infimum. -/
def Interval (Λ : ℝ≥0∞) : Prop :=
  ENNReal.ofReal (0.83885000000381 : ℝ) <
      ENNReal.ofReal ((60445512758990871 : ℝ) / (2 : ℝ) ^ 56) ∧
  ENNReal.ofReal ((60445512758990871 : ℝ) / (2 : ℝ) ^ 56) ≤ Λ ∧
  Λ < ENNReal.ofReal (0.84407416185983639547 : ℝ) ∧
  (0.84407416185983639547 : ℝ) - 60445512758990871 / (2 : ℝ) ^ 56 <
      0.00522416185602

theorem combine
    (lo : ENNReal.ofReal ((60445512758990871 : ℝ) / (2 : ℝ) ^ 56) ≤
      C13b.lebesgueUniversalCoverConst)
    (hi : sInf UpperPlacement.Areas < ENNReal.ofReal (0.84407416185983639547 : ℝ)) :
    Interval C13b.lebesgueUniversalCoverConst := by
  rw [same_constant] at hi
  have hp : 0 < (60445512758990871 : ℝ) / (2 : ℝ) ^ 56 := by norm_num
  exact ⟨(ENNReal.ofReal_lt_ofReal_iff hp).mpr decimal_lower, lo, hi, width_lt⟩

/-- Joint bound from the tree construction and the geometric placement
and rounding hypotheses that remain after the G-row checks. -/
theorem conditional_bounds {n U : Plane} {kept : Set Facet}
    (trees : C13b.LowerPoses.RotationTrees)
    (place : Placement (actual n U) kept)
    (rounding : Remaining (actual n U) kept (table UpperArea.dense)) :
    (sInf {a : ℝ≥0∞ | ∃ K : Set ℂ, Convex ℝ K ∧
      (∀ S : Set ℂ, Metric.ediam S ≤ 1 → ∃ g : ℂ ≃ᵢ ℂ, g '' S ⊆ K) ∧ volume K = a}
      = C13b.lebesgueUniversalCoverConst) ∧
    ENNReal.ofReal (0.83885000000381 : ℝ) <
      ENNReal.ofReal ((60445512758990871 : ℝ) / (2 : ℝ) ^ 56) ∧
    ENNReal.ofReal ((60445512758990871 : ℝ) / (2 : ℝ) ^ 56) ≤
      C13b.lebesgueUniversalCoverConst ∧
    C13b.lebesgueUniversalCoverConst < ENNReal.ofReal (0.84407416185983639547 : ℝ) ∧
    (0.84407416185983639547 : ℝ) - 60445512758990871 / (2 : ℝ) ^ 56 <
      0.00522416185602 :=
  ⟨same_constant, combine (C13b.LowerPoses.conditional_lower trees).1
    (UpperPlacement.dense_after_G place rounding)⟩

/-- Interface without any certificate-tree or rounding parameters. A lower
bound on areas of convex sets containing the 24 tests, and common placement
of each constant-width body against the entire dense table, suffice. -/
theorem of_tests_and_supports
    (lower : ∀ K : Set ℂ, Convex ℝ K → ∀ g : Fin 24 → (ℂ ≃ᵢ ℂ),
      (∀ j, g j '' C13b.LowerEvidence.tests j ⊆ K) →
      ENNReal.ofReal ((60445512758990871 : ℝ) / (2 : ℝ) ^ 56) ≤ volume K)
    (upper : ∀ M : Set Plane, WidthOne M → ∃ g : Plane ≃ᵢ Plane,
      ∀ r ∈ table UpperArea.dense, r.holds (g '' M)) :
    Interval (sInf {a : ℝ≥0∞ | ∃ K : Set ℂ, Convex ℝ K ∧
      (∀ S : Set ℂ, Metric.ediam S ≤ 1 → ∃ g : ℂ ≃ᵢ ℂ, g '' S ⊆ K) ∧ volume K = a}) ∧
    Interval C13b.lebesgueUniversalCoverConst := by
  have lo : ENNReal.ofReal ((60445512758990871 : ℝ) / (2 : ℝ) ^ 56) ≤
      sInf UpperPlacement.Areas := by
    unfold UpperPlacement.Areas
    apply le_sInf
    rintro _ ⟨K, hc, hu, rfl⟩
    obtain ⟨g, hg⟩ := C13b.LowerEvidence.simultaneous_placements K hu
    exact lower K hc g hg
  rw [same_constant] at lo
  have h := combine lo (UpperPlacement.conditional_dense_of_supports upper)
  change Interval (sInf UpperPlacement.Areas) ∧ Interval C13b.lebesgueUniversalCoverConst
  rw [same_constant]
  exact ⟨h, h⟩

end Bounds

#print Bounds.Interval
#check Bounds.conditional_bounds
#check Bounds.of_tests_and_supports
#print axioms Bounds.same_constant
#print axioms Bounds.decimal_lower
#print axioms Bounds.width_exact
#print axioms Bounds.width_lt
#print axioms Bounds.conditional_bounds
#print axioms Bounds.of_tests_and_supports
