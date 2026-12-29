module

public import Extension4854.UConclusion
import Extension4854.UErrors
import Extension4854.UAreaCheck

/-!
# A convex universal cover of area below 0.844080985481988250776728067498377050139070577582
The statement below uses only the metric, Lebesgue measure, convexity,
and isometries of the Euclidean plane. No geometric or numerical premises.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

set_option autoImplicit false

namespace Solution4854

theorem lebesgue_4854 :
    sInf {a : ℝ≥0∞ | ∃ K : Set ℂ, Convex ℝ K ∧
      (∀ S : Set ℂ, Metric.ediam S ≤ 1 → ∃ g : ℂ ≃ᵢ ℂ, g '' S ⊆ K) ∧
      volume K = a}
    < ENNReal.ofReal (0.844080985481988250776728067498377050139070577582 : ℝ) := by
  obtain ⟨hc,hu,hv⟩ := C13b.polygon4854_ediam
  refine lt_of_le_of_lt ?_ hv
  exact csInf_le (OrderBot.bddBelow _) ⟨C13b.exactPolySet C13b.UCheck.planes4854,hc,hu,rfl⟩

theorem lebesgue_4854_pairwise :
    sInf {a : ℝ | 0 ≤ a ∧ ∃ K : Set ℂ,
      (Convex ℝ K ∧ ∀ S : Set ℂ, (∀ x ∈ S, ∀ y ∈ S, dist x y ≤ 1) →
        ∃ g : ℂ ≃ᵢ ℂ, g '' S ⊆ K) ∧ volume K = ENNReal.ofReal a}
    < (0.844080985481988250776728067498377050139070577582 : ℝ) :=
  C13b.lebesgue_4854_real

end Solution4854

#print axioms C13b.UCheck.count4854
#print axioms C13b.UCheck.area4854
#print axioms C13b.UCheck.planes4854_ready
#print axioms C13b.exactPoly_volume_lt_fraction
#print axioms C13b.ZG.Fine.place_balanced
#print axioms C13b.ZG.Fine.universal_cover
#print axioms C13b.certified_list_universal
#print axioms C13b.closedCertified
#print axioms C13b.universal_cover_4854
#print axioms C13b.volume_4854_lt
#print axioms C13b.polygon4854_raw
#print axioms C13b.polygon4854_ediam
#print axioms C13b.polygon4854_euclidean
#print axioms C13b.lebesgue_4854_lt
#print axioms C13b.lebesgue_4854_from_definition
#print axioms C13b.lebesgue_4854_real
#print axioms C13b.lebesgue_4854_euclidean
#print axioms Solution4854.lebesgue_4854
#print axioms Solution4854.lebesgue_4854_pairwise
