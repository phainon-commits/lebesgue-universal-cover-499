module

public import LebesgueCover.Original
import LebesgueCover.Checks499

/-!
# A convex universal cover of area below 0.84408099
The statement below uses only the metric, Lebesgue measure, convexity,
and isometries of the Euclidean plane. No geometric or numerical premises.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

set_option autoImplicit false

namespace Solution

theorem lebesgue_499 :
    sInf {a : ℝ≥0∞ | ∃ K : Set ℂ, Convex ℝ K ∧
      (∀ S : Set ℂ, Metric.ediam S ≤ 1 → ∃ g : ℂ ≃ᵢ ℂ, g '' S ⊆ K) ∧
      volume K = a}
    < ENNReal.ofReal (0.84408099 : ℝ) := by
  obtain ⟨hc,hu,hv⟩ := C13b.polygon499_ediam
  refine lt_of_le_of_lt ?_ hv
  exact csInf_le (OrderBot.bddBelow _) ⟨C13b.exactPolySet C13b.planes499,hc,hu,rfl⟩

theorem lebesgue_499_pairwise :
    sInf {a : ℝ | 0 ≤ a ∧ ∃ K : Set ℂ,
      (Convex ℝ K ∧ ∀ S : Set ℂ, (∀ x ∈ S, ∀ y ∈ S, dist x y ≤ 1) →
        ∃ g : ℂ ≃ᵢ ℂ, g '' S ⊆ K) ∧ volume K = ENNReal.ofReal a}
    < (0.84408099 : ℝ) :=
  C13b.lebesgue_499_real

end Solution

#print axioms Solution.lebesgue_499
#print axioms Solution.lebesgue_499_pairwise
