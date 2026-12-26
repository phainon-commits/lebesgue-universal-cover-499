module

public import LebesgueCover.UpperBound
public import Mathlib.Topology.EMetricSpace.Diam

/-!
## Equivalent formulations

"Diameter at most one" also works via the extended diameter, even for empty
or unbounded test sets. For a real-valued infimum we take nonnegative
finite areas, then prove that this gives the same constant.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace C13b

theorem hasUnitDiameter_iff_ediam_le (S : Set ℂ) :
    HasUnitDiameter S ↔ Metric.ediam S ≤ 1 := by
  rw [← ENNReal.ofReal_one, Metric.ediam_le_iff]
  simp only [HasUnitDiameter, edist_le_ofReal (by norm_num : (0 : ℝ) ≤ 1)]

theorem polygon499_ediam :
    Convex ℝ (exactPolySet planes499) ∧
    (∀ S : Set ℂ, Metric.ediam S ≤ 1 →
      ∃ g : ℂ ≃ᵢ ℂ, g '' S ⊆ exactPolySet planes499) ∧
    volume (exactPolySet planes499) < ENNReal.ofReal (0.84408099 : ℝ) :=
  ⟨polygon499_raw.1, fun S h => polygon499_raw.2.1 S ((hasUnitDiameter_iff_ediam_le S).mpr h),
    polygon499_raw.2.2⟩

def finiteCoverAreas : Set ℝ :=
  {a : ℝ | 0 ≤ a ∧ ∃ K : Set ℂ, IsConvexUniversalCover K ∧ volume K = ENNReal.ofReal a}

theorem finiteCoverAreas_nonempty : finiteCoverAreas.Nonempty := by
  have hf := ne_top_of_lt polygon499_raw.2.2
  exact ⟨(volume (exactPolySet planes499)).toReal, ENNReal.toReal_nonneg, _,
    polygon499_witness.1, (ENNReal.ofReal_toReal hf).symm⟩

theorem ofReal_real_inf_eq :
    ENNReal.ofReal (sInf finiteCoverAreas) = lebesgueUniversalCoverConst := by
  have hnn : (0 : ℝ) ∈ lowerBounds finiteCoverAreas := fun _ hx => hx.1
  have hfin : lebesgueUniversalCoverConst ≠ ⊤ := ne_top_of_lt lebesgue_499_lt
  refine le_antisymm ?_ ?_
  · apply le_sInf
    rintro a ⟨K,hK,rfl⟩
    by_cases h : volume K = ⊤
    · rw [h]
      exact le_top
    have hb : (volume K).toReal ∈ finiteCoverAreas :=
      ⟨ENNReal.toReal_nonneg, K, hK, (ENNReal.ofReal_toReal h).symm⟩
    exact (ENNReal.ofReal_le_ofReal (csInf_le ⟨0,hnn⟩ hb)).trans_eq (ENNReal.ofReal_toReal h)
  · have h : lebesgueUniversalCoverConst.toReal ≤ sInf finiteCoverAreas := by
      apply le_csInf finiteCoverAreas_nonempty
      rintro a ⟨ha,K,hK,heq⟩
      have hi := lebesgueUniversalCoverConst_le_of_cover hK
      rw [heq] at hi
      exact ENNReal.toReal_le_of_le_ofReal ha hi
    exact (ENNReal.ofReal_toReal hfin).symm.trans_le (ENNReal.ofReal_le_ofReal h)

theorem lebesgue_499_real :
    sInf {a : ℝ | 0 ≤ a ∧ ∃ K : Set ℂ,
      (Convex ℝ K ∧ ∀ S : Set ℂ, (∀ x ∈ S, ∀ y ∈ S, dist x y ≤ 1) →
        ∃ g : ℂ ≃ᵢ ℂ, g '' S ⊆ K) ∧ volume K = ENNReal.ofReal a}
    < (0.84408099 : ℝ) := by
  change sInf finiteCoverAreas < (0.84408099 : ℝ)
  by_contra hn
  have hu := ENNReal.ofReal_le_ofReal (le_of_not_gt hn)
  rw [ofReal_real_inf_eq] at hu
  exact (not_lt_of_ge hu) lebesgue_499_from_definition

end C13b
