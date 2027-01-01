import LowerMove

/-!
# Normalize positions and orientation ranges before area estimation

The hypotheses in WindowTrees involve centered disks, a fixed orientation
of the order-three body and at most twelve degrees for the order-five one.
There is no truncation of translation distances in this normalization.
-/

open MeasureTheory

namespace C13b.LowerWindow

open C13b.LowerTrials C13b.LowerTurns C13b.LowerPoses C13b.LowerMove
open C13b.LowerEvidence C13b.Lower838850 C13b.LowerRigid

def Window (K : Set Plane) (t : Fin 24 → Plane) (θ : Fin 24 → ℝ) : Prop :=
  Placed K t θ ∧ t 0 = 0 ∧ θ 0 = 0 ∧ θ 1 = 0 ∧
    0 ≤ θ 2 ∧ θ 2 ≤ Real.pi / 15 ∧
    ∀ j : Fin 24, 3 ≤ j.val → 0 ≤ θ j ∧ θ j < period j

theorem transfer {K : Set Plane} {t : Fin 24 → Plane} {θ : Fin 24 → ℝ}
    (hp : Placed K t θ) (ρ : Plane ≃ᵢ Plane) (hρ : ρ 0 = 0) (j : Fin 24)
    (z : Plane) (hz : ρ z ∈ rotIso (θ j) '' tests j) :
    z + ρ.symm (t j - t 0) ∈ (ρ.trans (transIso (t 0))) ⁻¹' K := by
  change ρ (z + ρ.symm (t j - t 0)) + t 0 ∈ K
  rw [rebase ρ hρ]
  obtain ⟨x, hx, he⟩ := hz
  rw [← he]
  exact hp j x hx

noncomputable def reduced (r : ℝ) (α : Fin 24 → ℝ) (j : Fin 24) : ℝ :=
  if j.val < 2 then 0 else if j.val = 2 then r else α j

theorem normalize {K : Set Plane} {t : Fin 24 → Plane} {θ : Fin 24 → ℝ}
    (hp : Placed K t θ) :
    ∃ (g : Plane ≃ᵢ Plane) (u : Fin 24 → Plane) (β : Fin 24 → ℝ),
      Window (g ⁻¹' K) u β ∧ ∀ i j, ‖u i - u j‖ = ‖t i - t j‖ := by
  obtain ⟨ρ, r, hρ, hl, hu, h₁, h₂⟩ := choose_frame (θ 1) (θ 2)
  obtain ⟨α, hα⟩ := Classical.axiomOfChoice (fun j => carry_slot ρ hρ j (θ j))
  let g := ρ.trans (transIso (t 0))
  let u := fun j => ρ.symm (t j - t 0)
  have h₀ : ρ.symm 0 = 0 := by
    apply ρ.injective
    rw [ρ.apply_symm_apply, hρ]
  have hu₀ : u 0 = 0 := by
    change ρ.symm (t 0 - t 0) = 0
    rw [sub_self, h₀]
  refine ⟨g, u, reduced r α, ⟨?_, hu₀, rfl, rfl, hl, hu, ?_⟩, ?_⟩
  · intro j z hz
    by_cases h0 : j = 0
    · subst j
      change rotIso 0 z + u 0 ∈ g ⁻¹' K
      rw [rot_zero, hu₀, add_zero]
      change ρ z + t 0 ∈ K
      apply placed_disk hp
      rw [fixed_norm ρ hρ]
      exact hz
    by_cases h1 : j = 1
    · subst j
      change rotIso 0 z + ρ.symm (t 1 - t 0) ∈ g ⁻¹' K
      rw [rot_zero]
      exact transfer hp ρ hρ 1 z (h₁ z hz)
    by_cases h2 : j = 2
    · subst j
      exact transfer hp ρ hρ 2 (rotIso r z) (h₂ z hz)
    have hj : 3 ≤ j.val := by omega
    rw [reduced, if_neg (by omega : ¬j.val < 2), if_neg (by omega : ¬j.val = 2)]
    exact transfer hp ρ hρ j _ ((hα j).2.2 z hz)
  · intro j hj
    rw [reduced, if_neg (by omega : ¬j.val < 2), if_neg (by omega : ¬j.val = 2)]
    exact ⟨(hα j).1, (hα j).2.1⟩
  · intro i j
    change ‖ρ.symm (t i - t 0) - ρ.symm (t j - t 0)‖ = _
    rw [← dist_eq_norm, ρ.symm.dist_eq, dist_eq_norm, sub_sub_sub_cancel_right]

theorem normalized_placements (K : Set ℂ) (hK : Convex ℝ K)
    (hu : ∀ S : Set ℂ, Metric.ediam S ≤ 1 → ∃ g : ℂ ≃ᵢ ℂ, g '' S ⊆ K) :
    ∃ (S : Set Plane) (t : Fin 24 → Plane) (θ : Fin 24 → ℝ),
      Convex ℝ S ∧ volume S = volume K ∧ Window S t θ := by
  obtain ⟨_, _, hp⟩ := direct_placements K hu
  obtain ⟨g, t, θ, hw, _⟩ := normalize hp
  exact ⟨g ⁻¹' K, t, θ, convex_pre g hK, volume_pre g K, hw⟩

def WindowTrees : Prop :=
  ∀ K : Set Plane, Convex ℝ K → volume K < offsetBound →
    ∀ (t : Fin 24 → Plane) (θ : Fin 24 → ℝ), Window K t θ → Nonempty (LocalData K)

theorem to_rotation (h : WindowTrees) : RotationTrees := by
  intro K hK hv t θ hp
  obtain ⟨g, u, β, hw, _⟩ := normalize hp
  have e := volume_pre g K
  obtain ⟨d⟩ := h _ (convex_pre g hK) (e.trans_lt hv) u β hw
  exact move_data e d

theorem conditional_lower (h : WindowTrees) :
    ENNReal.ofReal ((60445512758990871 : ℝ) / (2 : ℝ) ^ 56) ≤
        lebesgueUniversalCoverConst ∧
    ENNReal.ofReal (0.83885000000381 : ℝ) < lebesgueUniversalCoverConst :=
  LowerPoses.conditional_lower (to_rotation h)

end C13b.LowerWindow

#print axioms C13b.LowerWindow.transfer
#print axioms C13b.LowerWindow.normalize
#print axioms C13b.LowerWindow.normalized_placements
#print axioms C13b.LowerWindow.to_rotation
#print axioms C13b.LowerWindow.conditional_lower
#print C13b.LowerWindow.Window
#print C13b.LowerWindow.WindowTrees
#check C13b.LowerWindow.normalized_placements
#check C13b.LowerWindow.conditional_lower
