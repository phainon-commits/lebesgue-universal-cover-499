import LowerGrid06
import LowerGrid07
import LowerGrid08
import LowerGrid09
import LowerGrid10
import LowerGrid11
import LowerGrid12
import LowerGrid13
import LowerGrid14
import LowerGrid15
import LowerGrid16
import LowerGrid17
import LowerGrid18
import LowerGrid19
import LowerGrid20
import LowerGrid21
import LowerGrid22
import LowerGrid23

/-!
# Concrete trial family and conditional lower bound

The only input to the final theorem is the explicit geometric and tree
construction. Its independent trial-diameter premise has been discharged.
-/

open Set MeasureTheory
open scoped ENNReal

namespace C13b.LowerEvidence

open C13b.LowerGrid C13b.LowerTrials C13b.Lower838850

/-- This selector is used on indices 0 through 17. It represents the
    H8C trial slots 6 through 23, with slot 23 in the final branch. -/
def verified : ℕ → {xs : List Grid // checked xs}
  | 0 => ⟨expand samples06, checked06⟩
  | 1 => ⟨expand samples07, checked07⟩
  | 2 => ⟨expand samples08, checked08⟩
  | 3 => ⟨expand samples09, checked09⟩
  | 4 => ⟨expand samples10, checked10⟩
  | 5 => ⟨expand samples11, checked11⟩
  | 6 => ⟨expand samples12, checked12⟩
  | 7 => ⟨expand samples13, checked13⟩
  | 8 => ⟨expand samples14, checked14⟩
  | 9 => ⟨expand samples15, checked15⟩
  | 10 => ⟨expand samples16, checked16⟩
  | 11 => ⟨expand samples17, checked17⟩
  | 12 => ⟨expand samples18, checked18⟩
  | 13 => ⟨expand samples19, checked19⟩
  | 14 => ⟨expand samples20, checked20⟩
  | 15 => ⟨expand samples21, checked21⟩
  | 16 => ⟨expand samples22, checked22⟩
  | _ => ⟨expand samples23, checked23⟩

def clouds (i : Fin 18) : List Grid := (verified i.val).val

theorem all_checked (i : Fin 18) : checked (clouds i) := (verified i.val).property

noncomputable def tests : Fin 24 → Set Plane := family clouds

theorem admissible (j : Fin 24) : Metric.ediam (tests j) ≤ 1 :=
  family_diameter clouds all_checked j

/-- No information about a search certificate is used to choose these
    placements. They may use different isometries of the same plane. -/
theorem simultaneous_placements (K : Set ℂ)
    (hu : ∀ S : Set ℂ, Metric.ediam S ≤ 1 → ∃ g : ℂ ≃ᵢ ℂ, g '' S ⊆ K) :
    ∃ g : Fin 24 → (ℂ ≃ᵢ ℂ), ∀ j, g j '' tests j ⊆ K :=
  Classical.axiomOfChoice fun j => hu (tests j) (admissible j)

theorem conditional (geometry : GeometryAndTrees tests) :
    ENNReal.ofReal ((60445512758990871 : ℝ) / (2 : ℝ) ^ 56) ≤ originalConstant ∧
    ENNReal.ofReal (0.83885000000381 : ℝ) < originalConstant :=
  from_ediam tests admissible geometry

theorem conditional_C13b (geometry : GeometryAndTrees tests) :
    ENNReal.ofReal ((60445512758990871 : ℝ) / (2 : ℝ) ^ 56) ≤
        lebesgueUniversalCoverConst ∧
    ENNReal.ofReal (0.83885000000381 : ℝ) < lebesgueUniversalCoverConst := by
  rw [← original_eq]
  exact conditional geometry

end C13b.LowerEvidence

#print axioms C13b.LowerEvidence.all_checked
#print axioms C13b.LowerEvidence.admissible
#print axioms C13b.LowerEvidence.simultaneous_placements
#print axioms C13b.LowerEvidence.conditional
#print axioms C13b.LowerEvidence.conditional_C13b
#check C13b.LowerEvidence.simultaneous_placements
#check C13b.LowerEvidence.conditional_C13b
