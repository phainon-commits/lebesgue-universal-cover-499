module

public import LebesgueCover.CapArc
public import LebesgueCover.FrameNumerics

@[expose] public section

open Set Real Complex

namespace C13b.ZG

private lemma frame_sigma_gamma_small :
    0 ≤ σ_R ∧ σ_R + γ_R < Real.pi / 2 ∧ Real.sin (σ_R + γ_R) < 0.14 := by
  have hsψ : Real.sin ψ_R < 1 / 2 := by rw [frame_psi_trig.2]; norm_num [a_R]
  have hσ : 0 ≤ σ_R := by
    by_contra! hn
    have hangle : Real.pi / 6 ≤ ψ_R := by dsimp [σ_R] at hn; linarith
    have hs := Real.sin_le_sin_of_le_of_le_pi_div_two
      (show -(Real.pi / 2) ≤ Real.pi / 6 by linarith only [Real.pi_pos])
      frame_psi_bounds.2.le hangle
    rw [Real.sin_pi_div_six] at hs
    linarith only [hs, hsψ]
  have hπ : σ_R + γ_R < Real.pi / 2 := by
    dsimp [σ_R]
    linarith only [Real.two_le_pi, frame_psi_bounds.1, frame_gamma_upper]
  have hsg₀ : 0 ≤ Real.sin (ψ_R - γ_R) := by
    apply Real.sin_nonneg_of_nonneg_of_le_pi
    · linarith only [frame_psi_bounds.1, frame_gamma_upper]
    · linarith only [frame_psi_bounds.2, frame_gamma_pos, Real.pi_pos]
  have hr : (0.866 : ℝ) < Real.sqrt 3 / 2 := by
    nlinarith only [Real.sqrt_nonneg (3 : ℝ), Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  have hγc := congrArg Complex.re (unitVec_two_arctan (5371 / 100000))
  have hγs := congrArg Complex.im (unitVec_two_arctan (5371 / 100000))
  change Real.cos γ_R = (1 - (5371 / 100000 : ℝ) ^ 2) / (1 + (5371 / 100000 : ℝ) ^ 2) at hγc
  change Real.sin γ_R = 2 * (5371 / 100000 : ℝ) / (1 + (5371 / 100000 : ℝ) ^ 2) at hγs
  have hnum : Real.cos (ψ_R - γ_R) / 2 - 0.866 * Real.sin (ψ_R - γ_R) < 0.14 := by
    rw [Real.cos_sub, Real.sin_sub, frame_psi_trig.1, frame_psi_trig.2, hγc, hγs]
    norm_num [a_R]
  refine ⟨hσ, hπ, ?_⟩
  rw [show σ_R + γ_R = Real.pi / 6 - (ψ_R - γ_R) by unfold σ_R; ring,
    Real.sin_sub, Real.sin_pi_div_six, Real.cos_pi_div_six]
  linarith only [hnum, mul_le_mul_of_nonneg_right hr.le hsg₀]

private lemma frame_turn_bounds {s : ℝ} (hs : 0 ≤ s) (ht : s ≤ σ_R + γ_R) :
    0 ≤ Real.cos s ∧ 0 ≤ Real.sin s ∧ Real.sin s ≤ 0.14 ∧
      (Real.sin s = 0 → s = 0) := by
  have hπ := frame_sigma_gamma_small.2.1
  have hsπ := ht.trans_lt hπ
  have hs₀ : -(Real.pi / 2) < s := by linarith only [hs, Real.pi_pos]
  refine ⟨(Real.cos_pos_of_mem_Ioo ⟨hs₀, hsπ⟩).le,
    Real.sin_nonneg_of_nonneg_of_le_pi hs (by linarith only [hsπ, Real.pi_pos]), ?_, ?_⟩
  · exact (Real.sin_le_sin_of_le_of_le_pi_div_two hs₀.le hπ.le ht).trans
      frame_sigma_gamma_small.2.2.le
  · exact (Real.sin_eq_zero_iff_of_lt_of_lt (by linarith only [hs, Real.pi_pos])
      (by linarith only [hsπ, Real.pi_pos])).mp

private lemma frame_ccw_tangent {M : Set Plane} (hM : IsOrbiform M) (hsub : M ⊆ regHex)
    {a b : ℝ} {x y : Plane} (hx : IsAngleSupport M a x) (hy : IsAngleSupport M b y)
    (hpos : 0 ≤ dot2 (Jvec (unitVec a)) x)
    (hd : 0 ≤ b - a) (hD : b - a ≤ σ_R + γ_R) :
    -(0.14 * (1 / Real.sqrt 3)) ≤ dot2 (Jvec (unitVec b)) y := by
  obtain ⟨hc, hs, hs', hz⟩ := frame_turn_bounds hd hD
  exact angle_support_ccw_tangent_lower hM hx hy hc hs hs' (by positivity)
    (regHex_norm_le (hsub hx.1)) hpos (fun he => sub_eq_zero.mp (hz he))

private lemma frame_cw_neg_tangent {M : Set Plane} (hM : IsOrbiform M) (hsub : M ⊆ regHex)
    {a b : ℝ} {x y : Plane} (hx : IsAngleSupport M a x) (hy : IsAngleSupport M b y)
    (hpos : 0 ≤ -dot2 (Jvec (unitVec a)) x)
    (hd : 0 ≤ a - b) (hD : a - b ≤ σ_R + γ_R) :
    -(0.14 * (1 / Real.sqrt 3)) ≤ -dot2 (Jvec (unitVec b)) y := by
  obtain ⟨hc, hs, hs', hz⟩ := frame_turn_bounds hd hD
  have he : b - a = -(a - b) := by ring
  refine angle_support_cw_neg_tangent_lower hM hx hy ?_ ?_ ?_ (by positivity)
    (regHex_norm_le (hsub hx.1)) hpos ?_
  · simpa only [he, Real.cos_neg] using hc
  · rw [he, Real.sin_neg]; linarith only [hs]
  · simpa only [he, Real.sin_neg, neg_neg] using hs'
  · intro hh
    rw [he, Real.sin_neg, neg_eq_zero] at hh
    exact (sub_eq_zero.mp (hz hh)).symm

private lemma lower_F_initial_support {M : Set Plane} (hM : IsOrbiform M)
    (hsub : M ⊆ regHex) (hL : DoubleLower M) :
    ∃ x, IsAngleSupport M (5 * Real.pi / 6 + σ_R) x ∧
      0 < -dot2 (Jvec (unitVec (5 * Real.pi / 6 + σ_R))) x := by
  let W := reflIso (2 * Real.pi / 3)
  have hW := hM.image_isometry W
  have hWsub : W '' M ⊆ regHex := by
    rintro _ ⟨z, hz, rfl⟩
    exact lower_refl_regHex (hsub hz)
  obtain ⟨p, hp, hd, _⟩ := hW.exists_support_point Aminus_R
  obtain ⟨capW⟩ := hL.reflect.capPair hW hWsub
  have htan := capW.ntan_pos hW hL.2 hp hd
  have ha : 2 * (2 * Real.pi / 3) - (Real.pi / 2 - σ_R) = 5 * Real.pi / 6 + σ_R := by ring
  obtain ⟨x, hx, rfl⟩ := hp
  refine ⟨x, ⟨hx, ?_⟩, ?_⟩
  · rw [Aminus_R_eq, dot2_unitVec_reflIso, ha] at hd
    change dot2 (unitVec (5 * Real.pi / 6 + σ_R)) x =
      hAng (reflIso (2 * Real.pi / 3) '' M) (Real.pi / 2 - σ_R) at hd
    rw [hM.hAng_refl, ha] at hd
    exact hd
  · rw [Aminus_R_eq, Jvec_unitVec, dot2_unitVec_reflIso,
      show 2 * (2 * Real.pi / 3) - (Real.pi / 2 - σ_R + Real.pi / 2) = 5 * Real.pi / 6 + σ_R - Real.pi / 2 by ring,
      show 5 * Real.pi / 6 + σ_R - Real.pi / 2 =
        (5 * Real.pi / 6 + σ_R + Real.pi / 2) - Real.pi by ring] at htan
    have he : unitVec ((5 * Real.pi / 6 + σ_R + Real.pi / 2) - Real.pi) =
        -unitVec (5 * Real.pi / 6 + σ_R + Real.pi / 2) := by
      have he' := unitVec_add_pi ((5 * Real.pi / 6 + σ_R + Real.pi / 2) - Real.pi)
      rw [sub_add_cancel] at he'
      rw [he', neg_neg]
    rw [he, dot2_neg_left] at htan
    rwa [Jvec_unitVec]

/-- A second recentering preserves a uniform lower bound on every face contact. -/
lemma second_contacts_lower_R {M : Set Plane} (hM : IsOrbiform M) (hsub : M ⊆ regHex)
    (hL : DoubleLower M) {h : ℝ} {q : Plane} (hh : 0 ≤ h) (hhγ : h ≤ γ_R)
    (hsub' : centeredFrame M (Real.pi / 6 + h) q ⊆ regHex)
    (ho : ‖frameOrigin (Real.pi / 6 + h) q‖ < 0.023) {d b c : ℝ}
    (hC : HexContacts (centeredFrame M (Real.pi / 6 + h) q) d b c) :
    -0.105 < d ∧ -0.105 < b ∧ -0.105 < c := by
  let θ := Real.pi / 6 + h
  have hM' := centeredFrame_orbiform hM θ q
  have hq : ‖q‖ < 0.023 := by simpa only [frameOrigin_norm] using ho
  have hJq (a : ℝ) : |dot2 (Jvec (unitVec a)) q| < 0.023 := by
    have hk := abs_dot2_le_norm_mul_norm (Jvec (unitVec a)) q
    rw [norm_Jvec, norm_unitVec, one_mul] at hk
    exact hk.trans_lt hq
  have hR : (0.14 : ℝ) * (1 / Real.sqrt 3) < 0.082 := by
    have hsqrt : 0 < Real.sqrt 3 := by positivity
    have hlower : (1.72 : ℝ) < Real.sqrt 3 := by
      nlinarith only [hsqrt, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    rw [mul_one_div, div_lt_iff₀ hsqrt]
    linarith only [hlower]
  have hσ := frame_sigma_gamma_small.1
  obtain ⟨cap⟩ := hL.capPair hM hsub
  obtain ⟨xB, hxB, hdB, _⟩ := hM.exists_support_point (-e0_R)
  obtain ⟨xA, hxA, hdA, _⟩ := hM.exists_support_point Aminus_R
  have heB : -e0_R = unitVec (Real.pi / 6) := by
    simpa only [capB, rotIso_angle_zero, zero_add] using capB_unitVec 0
  have hxBt := cap.B0tan_pos hM hxB hdB
  rw [heB] at hdB hxBt
  have hxAt := cap.ntan_pos hM hL.1 hxA hdA
  rw [Aminus_R_eq] at hdA hxAt
  obtain ⟨xF, hxF, hxFt⟩ := lower_F_initial_support hM hsub hL
  have hyU := (hC.support_u hM' hsub').lift_centeredFrame hM
  have hyV := (hC.support_v hM' hsub').lift_centeredFrame hM
  have hyW := (hC.support_w hM' hsub').lift_centeredFrame hM
  have hB : -(0.14 * (1 / Real.sqrt 3)) ≤
      dot2 (Jvec (unitVec (0 + θ))) (rotIso θ (M_R d + u_R) + frameOrigin θ q) := by
    refine frame_ccw_tangent hM hsub ⟨hxB, hdB⟩ hyU hxBt.le ?_ ?_
    · dsimp [θ]; linarith only [hh]
    · dsimp [θ]; linarith only [hhγ, hσ]
  have hA : -(0.14 * (1 / Real.sqrt 3)) ≤
      dot2 (Jvec (unitVec (Real.pi / 3 + θ))) (rotIso θ (N_R b + v_R) + frameOrigin θ q) := by
    refine frame_ccw_tangent hM hsub ⟨hxA, hdA⟩ hyV hxAt.le ?_ ?_
    · dsimp [θ]; linarith only [hh, hσ]
    · dsimp [θ]; linarith only [hhγ]
  have hF : -(0.14 * (1 / Real.sqrt 3)) ≤
      -dot2 (Jvec (unitVec (2 * Real.pi / 3 + θ))) (rotIso θ (L_R c + w_R) + frameOrigin θ q) := by
    rcases le_total h σ_R with hle | hle
    · refine frame_cw_neg_tangent hM hsub hxF hyW hxFt.le ?_ ?_
      · dsimp [θ]; linarith only [hle]
      · dsimp [θ]; linarith only [hh, frame_gamma_pos]
    · have hb := frame_ccw_tangent hM hsub (hxF.antipodal hM) (hyW.antipodal hM)
        (by rw [dot2_antipodal_tangent]; exact hxFt.le)
        (by dsimp [θ]; linarith only [hle]) (by dsimp [θ]; linarith only [hhγ, hσ])
      rwa [dot2_antipodal_tangent] at hb
  rw [lift_tangential_component, ← u_R_eq_unitVec, dot2_add_right, dot2_Ju_M_R,
    dot2_Jvec_self, add_zero] at hB
  rw [lift_tangential_component, ← v_R_eq_unitVec, dot2_add_right, dot2_Jv_N_R,
    dot2_Jvec_self, add_zero] at hA
  rw [lift_tangential_component, ← w_R_eq_unitVec, dot2_add_right, dot2_Jvec_self, add_zero] at hF
  have hct : -dot2 (Jvec w_R) (L_R c) = c := by
    rw [← dot2_neg_left, ← k_R, dot2_k_L_R]
  have hqu := (abs_lt.mp (hJq 0)).1
  have hqv := (abs_lt.mp (hJq (Real.pi / 3))).1
  have hqw := (abs_lt.mp (hJq (2 * Real.pi / 3))).2
  rw [← u_R_eq_unitVec] at hqu
  rw [← v_R_eq_unitVec] at hqv
  rw [← w_R_eq_unitVec] at hqw
  exact ⟨by linarith only [hB, hqu, hR], by linarith only [hA, hqv, hR],
    by linarith only [hF, hct, hqw, hR]⟩

end C13b.ZG
