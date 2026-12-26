module

public import LebesgueCover.CapArc
public import LebesgueCover.FrameNumerics

@[expose] public section

open Set Real Complex

namespace C13b.ZG

local notation "Wcap" => reflIso (2 * Real.pi / 3)

/-- A second balanced angle in the nonnegative half of the return interval,
after exchanging the original body with its reflection when needed. -/
lemma DoubleLower.exists_second_angle {M : Set Plane} (hL : DoubleLower M)
    (hM : IsOrbiform M) (hsub : M ⊆ regHex) :
    ∃ g : Plane ≃ᵢ Plane,
      IsOrbiform (g '' M) ∧ g '' M ⊆ regHex ∧ DoubleLower (g '' M) ∧
      ∃ h : ℝ, 0 ≤ h ∧ h < γ_R ∧ hexDev (g '' M) (Real.pi / 6 + h) = 0 := by
  obtain ⟨hminus, hplus⟩ := hL.second_angle_signs hM hsub
  have hends : Real.pi / 6 - γ_R ≤ Real.pi / 6 + γ_R := by
    linarith only [cap_gamma_pos]
  obtain ⟨t, ht, htz⟩ := intermediate_value_Icc' hends
    (IsOrbiform.continuous_hexDev hM).continuousOn ⟨hplus.le, hminus.le⟩
  have hleft_ne : Real.pi / 6 - γ_R ≠ t := by
    intro he
    rw [← he] at htz
    linarith only [hminus, htz]
  have hright_ne : t ≠ Real.pi / 6 + γ_R := by
    intro he
    rw [he] at htz
    linarith only [hplus, htz]
  have hleft : Real.pi / 6 - γ_R < t := lt_of_le_of_ne ht.1 hleft_ne
  have hright : t < Real.pi / 6 + γ_R := lt_of_le_of_ne ht.2 hright_ne
  by_cases hmid : Real.pi / 6 ≤ t
  · have hid : (IsometryEquiv.refl Plane) '' M = M := by
      change id '' M = M
      exact Set.image_id M
    refine ⟨IsometryEquiv.refl Plane, ?_⟩
    rw [hid]
    refine ⟨hM, hsub, hL, t - Real.pi / 6, by linarith only [hmid],
      by linarith only [hright], ?_⟩
    rw [show Real.pi / 6 + (t - Real.pi / 6) = t by ring, htz]
  · have hWsub : Wcap '' M ⊆ regHex := by
      rintro _ ⟨p, hp, rfl⟩
      exact lower_refl_regHex (hsub hp)
    have hmid' : t < Real.pi / 6 := lt_of_not_ge hmid
    refine ⟨Wcap, hM.image_isometry Wcap, hWsub, hL.reflect,
      Real.pi / 6 - t, by linarith only [hmid'], by linarith only [hleft], ?_⟩
    rw [hexDev_lower_reflect hM,
      show 2 * Real.pi / 3 - (Real.pi / 6 + (Real.pi / 6 - t)) = t + Real.pi / 3 by ring,
      IsOrbiform.hexDev_antiperiodic hM, htz, neg_zero]

/-- Bounds on the translation to the balanced frame reached at the second angle. -/
lemma DoubleLower.second_frame_bounds {M : Set Plane} (hL : DoubleLower M)
    (hM : IsOrbiform M) (hsub : M ⊆ regHex) {h : ℝ} {q : Plane}
    (hh : h ∈ Icc 0 γ_R) (hroot : hexDev M (Real.pi / 6 + h) = 0)
    (hsub' : centeredFrame M (Real.pi / 6 + h) q ⊆ regHex) :
    ‖frameOrigin (Real.pi / 6 + h) q‖ < 0.023 ∧
    ε_R < dot2 v_R (frameOrigin (Real.pi / 6 + h) q) := by
  obtain ⟨w⟩ := hL.capPair hM hsub
  obtain ⟨hA, hB, hF, hB'⟩ := w.return_support_bounds hM hL.1 hh
  have hA' : 0.0017 < hAng M (Real.pi / 3 + (Real.pi / 6 + h)) - 1 / 2 := by
    rwa [show (0.0017 : ℝ) = 17 / 10000 by norm_num]
  have hB₀ : -0.0003 ≤ hAng M (Real.pi / 6 + h) - 1 / 2 :=
    (by norm_num [ε_R] : (-0.0003 : ℝ) ≤ -ε_R).trans hB
  have hB₁ : hAng M (Real.pi / 6 + h) - 1 / 2 < 0.012 := by
    rwa [show (0.012 : ℝ) = 12 / 1000 by norm_num]
  have hF₁ : hAng M ((Real.pi / 6 + h) + 2 * Real.pi / 3) - 1 / 2 < 0.007 := by
    rwa [show (0.007 : ℝ) = 7 / 1000 by norm_num]
  exact ⟨second_frame_origin_norm hM hroot hsub' hB₀ hB₁ hA' hF₁,
    second_frame_v_component hM hsub' hh.1 (hh.2.trans frame_gamma_upper.le)
      CapCert.eps_pos.le (by norm_num [ε_R]) hB hA'⟩

/-- The half-turned image of the second frame cannot be double lower. -/
lemma DoubleLower.second_frame_halfturn_not_lower {M : Set Plane} (hL : DoubleLower M)
    (hM : IsOrbiform M) (hsub : M ⊆ regHex) {h : ℝ} {q : Plane}
    (hh : h ∈ Icc 0 γ_R) (hroot : hexDev M (Real.pi / 6 + h) = 0)
    (hsub' : centeredFrame M (Real.pi / 6 + h) q ⊆ regHex) :
    ¬ DoubleLower (rotIso Real.pi '' centeredFrame M (Real.pi / 6 + h) q) := by
  intro hL'
  obtain ⟨z, hz, s, hs, hzs⟩ := hL'.1.1
  have hM' := (centeredFrame_orbiform hM (Real.pi / 6 + h) q).image_isometry (rotIso Real.pi)
  have hp := hL'.halfturn_chord_projection hM' hz hs.1 hzs hh
  exact second_frame_halfturn_lower_impossible hsub
    (hL.second_frame_bounds hM hsub hh hroot hsub').2 hp hz

/-- The two contact bounds apply to any choice of the three face contacts. -/
lemma DoubleLower.contact_bounds {M : Set Plane} (hL : DoubleLower M) (hM : IsOrbiform M)
    (hsub : M ⊆ regHex) {d b c : ℝ} (hC : HexContacts M d b c) :
    d ≤ -0.12039 ∧ b ≤ -0.12039 := by
  obtain ⟨w⟩ := hL.capPair hM hsub
  have hC' : HexContacts M w.d w.b c :=
    HexContacts.of_negative hM hsub w.m_mem w.n_mem hC.negW
  obtain ⟨hd, hb, _⟩ := hC.unique hM hsub hC'
  have hnum : (0.12039 : ℝ) = 12039 / 100000 := by norm_num
  rw [hd, hb, hnum]
  exact ⟨w.contacts_lt.1.le, w.contacts_lt.2.le⟩

end C13b.ZG



