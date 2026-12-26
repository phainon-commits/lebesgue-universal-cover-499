module

public import LebesgueCover.ThreeAngles

/-!
# Lebesgue's planar convex universal covering constant

An explicit polygon, an infimum bound, and a theorem with all predicates
defining the constant expanded.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace C13b

theorem polygon499_witness :
    IsConvexUniversalCover (exactPolySet planes499) ∧
      volume (exactPolySet planes499) < ENNReal.ofReal (84408099 / 100000000 : ℝ) :=
  ⟨ZG.universal_cover_499, volume_499_lt⟩

theorem lebesgue_499_lt :
    lebesgueUniversalCoverConst < ENNReal.ofReal (84408099 / 100000000 : ℝ) :=
  lt_of_le_of_lt (lebesgueUniversalCoverConst_le_of_cover polygon499_witness.1)
    polygon499_witness.2

theorem c13b_lebesgue_universal_cover_ub :
    lebesgueUniversalCoverConst < ENNReal.ofReal (84408099 / 100000000 : ℝ) ∧
    ∃ K : Set Plane, IsConvexUniversalCover K ∧
      volume K < ENNReal.ofReal (84408099 / 100000000 : ℝ) :=
  ⟨lebesgue_499_lt, exactPolySet planes499, polygon499_witness⟩

/-- No assumptions on a test set beyond the pairwise distance bound. -/
theorem polygon499_raw :
    Convex ℝ (exactPolySet planes499) ∧
    (∀ S : Set ℂ, (∀ x ∈ S, ∀ y ∈ S, dist x y ≤ 1) →
        ∃ g : ℂ ≃ᵢ ℂ, g '' S ⊆ exactPolySet planes499) ∧
    volume (exactPolySet planes499) < ENNReal.ofReal (0.84408099 : ℝ) := by
  rw [show (0.84408099 : ℝ) = 84408099 / 100000000 by norm_num]
  exact ⟨polygon499_witness.1.1, polygon499_witness.1.2, polygon499_witness.2⟩

/-- The original definition uses Lebesgue area on the Euclidean plane. -/
theorem lebesgue_499_from_definition :
    sInf {a : ℝ≥0∞ | ∃ K : Set ℂ,
      (Convex ℝ K ∧ (∀ S : Set ℂ, (∀ x ∈ S, ∀ y ∈ S, dist x y ≤ 1) →
        ∃ g : ℂ ≃ᵢ ℂ, g '' S ⊆ K)) ∧ volume K = a}
    < ENNReal.ofReal (0.84408099 : ℝ) := by
  rw [show (0.84408099 : ℝ) = 84408099 / 100000000 by norm_num]
  exact lebesgue_499_lt

end C13b
