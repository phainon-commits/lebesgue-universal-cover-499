import LowerMirrors
import LowerRigid

/-!
# Eliminate reflections for the 24 explicit bodies

The translation vector is the image of the original origin. Thus all
distances between placement centers are retained at this step.
-/

open MeasureTheory

namespace C13b.LowerPoses

open C13b.LowerEvidence C13b.LowerTrials C13b.LowerMirrors C13b.LowerRigid
open C13b.Lower838850

def Placed (K : Set Plane) (t : Fin 24 → Plane) (θ : Fin 24 → ℝ) : Prop :=
  ∀ j, ∀ z ∈ tests j, rotIso (θ j) z + t j ∈ K

theorem direct_family (K : Set Plane) (g : Fin 24 → (Plane ≃ᵢ Plane))
    (hg : ∀ j, g j '' tests j ⊆ K) :
    ∃ θ : Fin 24 → ℝ, Placed K (fun j => g j 0) θ := by
  have step (j : Fin 24) :
      ∃ α : ℝ, ∀ z ∈ tests j, rotIso α z + g j 0 ∈ K := by
    obtain ⟨a, ha⟩ := mirror_tests j
    obtain ⟨r, hr⟩ := direct_image (g j) (tests j) a ha
    exact ⟨r, fun z hz => hg j (hr z hz)⟩
  exact Classical.axiomOfChoice step

theorem direct_placements (K : Set ℂ)
    (hu : ∀ S : Set ℂ, Metric.ediam S ≤ 1 → ∃ g : ℂ ≃ᵢ ℂ, g '' S ⊆ K) :
    ∃ t : Fin 24 → Plane, ∃ θ : Fin 24 → ℝ, Placed K t θ := by
  obtain ⟨g, hg⟩ := simultaneous_placements K hu
  exact ⟨fun j => g j 0, direct_family K g hg⟩

theorem placed_disk {K : Set Plane} {t : Fin 24 → Plane} {θ : Fin 24 → ℝ}
    (hp : Placed K t θ) {z : Plane} (hz : ‖z‖ ≤ 1 / 2) : z + t 0 ∈ K := by
  let g := rotIso (θ 0)
  have h : g.symm 0 = 0 := by
    apply g.injective
    rw [g.apply_symm_apply]
    change 0 = rotIso (θ 0) 0
    rw [rotIso_apply, mul_zero]
  have h' : g.symm z ∈ tests 0 := by
    change ‖g.symm z‖ ≤ 1 / 2
    rw [fixed_norm g.symm h]
    exact hz
  have hh := hp 0 _ h'
  change g (g.symm z) + t 0 ∈ K at hh
  rw [g.apply_symm_apply] at hh
  exact hh

def RotationTrees : Prop :=
  ∀ K : Set Plane, Convex ℝ K → volume K < offsetBound →
    ∀ (t : Fin 24 → Plane) (θ : Fin 24 → ℝ), Placed K t θ → Nonempty (LocalData K)

theorem to_geometry (h : RotationTrees) : GeometryAndTrees tests := by
  intro K hK hv g hg
  obtain ⟨θ, hθ⟩ := direct_family K g hg
  exact h K hK hv (fun j => g j 0) θ hθ

theorem conditional_lower (h : RotationTrees) :
    ENNReal.ofReal ((60445512758990871 : ℝ) / (2 : ℝ) ^ 56) ≤
        lebesgueUniversalCoverConst ∧
    ENNReal.ofReal (0.83885000000381 : ℝ) < lebesgueUniversalCoverConst :=
  conditional_C13b (to_geometry h)

end C13b.LowerPoses

#print axioms C13b.LowerPoses.direct_family
#print axioms C13b.LowerPoses.direct_placements
#print axioms C13b.LowerPoses.placed_disk
#print axioms C13b.LowerPoses.to_geometry
#print axioms C13b.LowerPoses.conditional_lower
#print C13b.LowerPoses.RotationTrees
#check C13b.LowerPoses.direct_placements
#check C13b.LowerPoses.conditional_lower
