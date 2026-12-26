module

public import LebesgueCover.FrameThird
public import LebesgueCover.FrameSecond
public import LebesgueCover.Geom

@[expose] public section

open Set Real Complex

namespace C13b.ZG

lemma frame_gamma_trig :
    0.994 < Real.cos γ_R ∧ Real.cos γ_R < 0.995 ∧
    0.107 < Real.sin γ_R ∧ Real.sin γ_R < 0.108 := by
  have hc := congrArg Complex.re (unitVec_two_arctan (5371 / 100000))
  have hs := congrArg Complex.im (unitVec_two_arctan (5371 / 100000))
  change Real.cos γ_R = (1 - (5371 / 100000 : ℝ) ^ 2) / (1 + (5371 / 100000 : ℝ) ^ 2) at hc
  change Real.sin γ_R = 2 * (5371 / 100000 : ℝ) / (1 + (5371 / 100000 : ℝ) ^ 2) at hs
  rw [hc, hs]
  norm_num

lemma frame_gamma_pos : 0 < γ_R := by
  unfold γ_R
  exact mul_pos (by norm_num) (Real.arctan_pos.mpr (by norm_num))

lemma frame_gamma_upper : γ_R < 0.108 := by
  have ht := Real.le_tan (Real.arctan_pos.mpr (by norm_num : (0 : ℝ) < 5371 / 100000)).le
    (Real.arctan_lt_pi_div_two (5371 / 100000))
  rw [Real.tan_arctan] at ht
  unfold γ_R
  linarith

lemma frame_gamma_double : 2 * γ_R < Real.pi / 6 := by
  linarith only [frame_gamma_upper, Real.two_le_pi]

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
lemma upper_segment_second_projection {h : ℝ} {z : Plane}
    (hh : 0 ≤ h) (hhγ : h ≤ γ_R) (hz : z ∈ segment ℝ R_R U_R) :
    0.523 < z.re * Real.sin h + z.im * Real.cos h := by
  have hURx : U_R.re < R_R.re := sub_pos.mp (pos_of_inIv (inIv_sub R_in.1 U_in.1) (by decide +kernel))
  have hURy : U_R.im < R_R.im := sub_pos.mp (pos_of_inIv (inIv_sub R_in.2 U_in.2) (by decide +kernel))
  have hUx : U_R.re < 0 := neg_of_inIv U_in.1 (by decide +kernel)
  have hUy : 0 < U_R.im := pos_of_inIv U_in.2 (by decide +kernel)
  have hmargin : 0.523 < U_R.re * 0.108 + U_R.im * 0.994 := by
    have hx : inIv (0.108 : ℝ) (ivRat 108 1000) :=
      by simpa [show (0.108 : ℝ) = 108 / 1000 by norm_num] using
        inIv_rat 108 (by decide : 0 < 1000)
    have hy : inIv (0.994 : ℝ) (ivRat 994 1000) :=
      by simpa [show (0.994 : ℝ) = 994 / 1000 by norm_num] using
        inIv_rat 994 (by decide : 0 < 1000)
    have hc : inIv (0.523 : ℝ) (ivRat 523 1000) :=
      by simpa [show (0.523 : ℝ) = 523 / 1000 by norm_num] using
        inIv_rat 523 (by decide : 0 < 1000)
    exact sub_pos.mp (pos_of_inIv
      (inIv_sub (inIv_add (inIv_mul U_in.1 hx) (inIv_mul U_in.2 hy)) hc) (by decide +kernel))
  have hγπ : γ_R ≤ Real.pi := by linarith only [frame_gamma_upper, Real.two_le_pi]
  have hCos : 0.994 < Real.cos h :=
    frame_gamma_trig.1.trans_le (Real.cos_le_cos_of_nonneg_of_le_pi hh hγπ hhγ)
  have hSin : Real.sin h ≤ 0.108 := (Real.sin_le hh).trans (hhγ.trans frame_gamma_upper.le)
  have hs₀ : 0 ≤ Real.sin h := Real.sin_nonneg_of_nonneg_of_le_pi hh (hhγ.trans hγπ)
  obtain ⟨a, b, ha, hb, hab, rfl⟩ := hz
  have hx : U_R.re ≤ (a • R_R + b • U_R).re := by
    simp only [Complex.add_re, Complex.smul_re, smul_eq_mul]
    nlinarith only [mul_nonneg ha (sub_nonneg.mpr hURx.le), congrArg (· * U_R.re) hab]
  have hy : U_R.im ≤ (a • R_R + b • U_R).im := by
    simp only [Complex.add_im, Complex.smul_im, smul_eq_mul]
    nlinarith only [mul_nonneg ha (sub_nonneg.mpr hURy.le), congrArg (· * U_R.im) hab]
  linarith only [hmargin, mul_le_mul_of_nonneg_right hx hs₀,
    mul_le_mul_of_nonneg_right hy (by linarith only [hCos] : 0 ≤ Real.cos h),
    mul_le_mul_of_nonpos_left hSin hUx.le, mul_le_mul_of_nonneg_left hCos.le hUy.le]

lemma upper_segment_second_projection_param {h : ℝ} {z : Plane}
    (hh : 0 ≤ h) (hhγ : h ≤ γ_R)
    (hz : ∃ t ∈ Icc (0 : ℝ) 1, z = R_R + t • (U_R - R_R)) :
    0.523 < z.re * Real.sin h + z.im * Real.cos h := by
  obtain ⟨t, ht, rfl⟩ := hz
  refine upper_segment_second_projection hh hhγ ⟨1 - t, t, sub_nonneg.mpr ht.2,
    ht.1, by ring, ?_⟩
  rw [sub_smul, one_smul, smul_sub]
  abel

lemma second_frame_upper_impossible_R {M : Set Plane} (hsub : M ⊆ regHex)
    {h : ℝ} {q z : Plane} {k : ℤ} (hh : 0 ≤ h) (hhγ : h ≤ γ_R)
    (ho : ‖frameOrigin (Real.pi / 6 + h) q‖ < 0.023) (hz : z ∈ segment ℝ R_R U_R)
    (hm : z ∈ rotIso (k * (Real.pi / 3)) '' centeredFrame M (Real.pi / 6 + h) q) :
    False :=
  second_frame_upper_impossible hsub ho (upper_segment_second_projection hh hhγ hz) hm

lemma frame_tau_bounds :
    0 < Real.pi / 6 - γ_R ∧ Real.pi / 6 - γ_R < 0.42 ∧
    0.908 < Real.cos (Real.pi / 6 - γ_R) ∧ Real.sin (Real.pi / 6 - γ_R) < 0.406 := by
  let τ := Real.pi / 6 - γ_R
  have hτ₀ : 0 < τ := by dsimp [τ]; linarith only [frame_gamma_upper, Real.two_le_pi]
  have hτπ : τ < Real.pi / 2 := by dsimp [τ]; linarith only [frame_gamma_pos, Real.pi_pos]
  have hr : (0.86 : ℝ) < Real.sqrt 3 / 2 := by
    nlinarith only [Real.sqrt_nonneg (3 : ℝ), Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  obtain ⟨hc, hc', hs, hs'⟩ := frame_gamma_trig
  have hmul₁ : (0.86 * 0.994 : ℝ) < (Real.sqrt 3 / 2) * Real.cos γ_R :=
    mul_lt_mul hr hc.le (by norm_num) (by linarith)
  have hmul₂ : (0.86 * 0.107 : ℝ) < (Real.sqrt 3 / 2) * Real.sin γ_R :=
    mul_lt_mul hr hs.le (by norm_num) (by linarith)
  have hτc : 0.908 < Real.cos τ := by
    dsimp [τ]
    rw [Real.cos_sub, Real.cos_pi_div_six, Real.sin_pi_div_six]
    linarith only [hmul₁, hs]
  have hτs : Real.sin τ < 0.406 := by
    dsimp [τ]
    rw [Real.sin_sub, Real.cos_pi_div_six, Real.sin_pi_div_six]
    linarith only [hmul₂, hc']
  have hτ₁ : τ < 0.42 := by
    by_contra! hbad
    have hmono := Real.sin_le_sin_of_le_of_le_pi_div_two
      (show -(Real.pi / 2) ≤ (0.42 : ℝ) by linarith only [Real.pi_pos]) hτπ.le hbad
    have htest := Real.sin_ge_sub_cube (by norm_num : (0 : ℝ) ≤ 0.42)
    linarith only [hmono, htest, hτs]
  exact ⟨hτ₀, hτ₁, hτc, hτs⟩

lemma frame_clockwise_estimates {t : ℝ} (ht : 0 ≤ t) (htτ : t ≤ Real.pi / 6 - γ_R) :
    1 / 2 ≤ 1 / 2 * Real.cos t - (-0.12039) * Real.sin t ∧
      1 / 2 * Real.sin t + (-0.12039) * Real.cos t < 0.095 := by
  have hτπ : Real.pi / 6 - γ_R < Real.pi / 2 := by
    linarith only [frame_gamma_pos, Real.pi_pos]
  obtain ⟨_, hτ₁, hτc, hτs⟩ := frame_tau_bounds
  have hcos : 0.908 < Real.cos t := by
    exact hτc.trans_le (Real.cos_le_cos_of_nonneg_of_le_pi ht
      (by linarith only [hτπ, Real.pi_pos]) htτ)
  have hsin : Real.sin t < 0.406 := by
    exact (Real.sin_le_sin_of_le_of_le_pi_div_two
      (by linarith only [ht, Real.pi_pos]) hτπ.le htτ).trans_lt hτs
  have hc₁ : 0.908 < Real.cos (t / 2) := by
    exact hτc.trans_le (Real.cos_le_cos_of_nonneg_of_le_pi (by linarith only [ht])
      (by linarith only [hτπ, Real.pi_pos]) (by linarith only [ht, htτ]))
  have hs₁ : Real.sin (t / 2) < 0.21 := by
    linarith only [Real.sin_le (by linarith only [ht] : 0 ≤ t / 2), htτ, hτ₁]
  have hs₀ : 0 ≤ Real.sin (t / 2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith only [ht])
      (by linarith only [htτ, hτπ, Real.pi_pos])
  have hfac : 0 ≤ Real.sin (t / 2) *
      (2 * (0.12039 : ℝ) * Real.cos (t / 2) - Real.sin (t / 2)) :=
    mul_nonneg hs₀ (by linarith only [hc₁, hs₁])
  have hcos2 := Real.cos_two_mul' (t / 2)
  have hsin2 := Real.sin_two_mul (t / 2)
  rw [show 2 * (t / 2) = t by ring] at hcos2 hsin2
  exact ⟨by nlinarith only [hfac, hcos2, hsin2, Real.sin_sq_add_cos_sq (t / 2)],
    by linarith only [hcos, hsin]⟩

lemma frame_psi_trig :
    Real.cos ψ_R = (1 - (2 * a_R) ^ 2) / (1 + (2 * a_R) ^ 2) ∧
    Real.sin ψ_R = 2 * (2 * a_R) / (1 + (2 * a_R) ^ 2) := by
  have hc := congrArg Complex.re (unitVec_two_arctan (2 * a_R))
  have hs := congrArg Complex.im (unitVec_two_arctan (2 * a_R))
  exact ⟨hc, hs⟩

lemma frame_psi_bounds : 0.46 < ψ_R ∧ ψ_R < Real.pi / 2 := by
  have hp : 0 < ψ_R := by
    unfold ψ_R
    exact mul_pos (by norm_num) (Real.arctan_pos.mpr (by norm_num [a_R]))
  have hs : 0.46 < Real.sin ψ_R := by rw [frame_psi_trig.2]; norm_num [a_R]
  refine ⟨hs.trans_le (Real.sin_le hp.le), ?_⟩
  have h := Real.arctan_lt_arctan_iff.mpr (show (2 * a_R : ℝ) < 1 by norm_num [a_R])
  rw [Real.arctan_one] at h
  unfold ψ_R
  linarith

lemma frame_clockwise_support {M : Set Plane} (hM : IsOrbiform M) (hsub : M ⊆ regHex)
    (hp : supportFn M p_R ≤ 1 / 2) {t : ℝ} (ht : 0 < t) (htτ : t ≤ Real.pi / 6 - γ_R) :
    hAng M (-t) - 1 / 2 ≤ 0.016 := by
  have hτ := frame_tau_bounds.2.1
  have htψ : t < ψ_R := by linarith only [htτ, hτ, frame_psi_bounds.1]
  have hψπ : ψ_R < Real.pi := by linarith only [frame_psi_bounds.2, Real.pi_pos]
  have hψ₀ : 0 < ψ_R := by linarith only [frame_psi_bounds.1]
  have hsψ := Real.sin_pos_of_pos_of_lt_pi hψ₀ hψπ
  have hn := hM.hAng_sublinear (-t) (ψ_R - t) t (by linarith) ht (by linarith)
  rw [show -t - (ψ_R - t) = -ψ_R by ring, neg_add_cancel,
    show (ψ_R - t) + t = ψ_R by ring, hAng_regHex_zero hM hsub] at hn
  have hp' : hAng M (-ψ_R) ≤ 1 / 2 := by simpa only [p_R_eq, hAng] using hp
  have hwidth : Real.sin ψ_R * hAng M (-t) ≤
      (Real.sin t + Real.sin (ψ_R - t)) / 2 := by
    linarith only [hn, mul_le_mul_of_nonneg_left hp' (Real.sin_nonneg_of_nonneg_of_le_pi ht.le
      (htψ.trans hψπ).le)]
  have hratio : 1 - Real.cos ψ_R = (2 * a_R) * Real.sin ψ_R := by
    rw [frame_psi_trig.1, frame_psi_trig.2]
    field_simp
    ring
  have hsum : Real.sin t + Real.sin (ψ_R - t) =
      Real.sin ψ_R * (Real.cos t + (2 * a_R) * Real.sin t) := by
    rw [Real.sin_sub]
    linear_combination Real.sin t * hratio
  rw [hsum] at hwidth
  have hwidth' : hAng M (-t) ≤ (Real.cos t + (2 * a_R) * Real.sin t) / 2 := by
    exact (mul_le_mul_iff_of_pos_left hsψ).mp (by linarith only [hwidth])
  let x : Plane := ⟨1, 2 * a_R⟩
  have hdot := dot2_le_norm_of_unit (norm_unitVec t) x
  change Real.cos t * 1 + Real.sin t * (2 * a_R) ≤ ‖x‖ at hdot
  have hsq : ‖x‖ ^ 2 = 1 + (2 * a_R) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    change 1 * 1 + (2 * a_R) * (2 * a_R) = _
    ring
  have hnum : ‖x‖ ^ 2 < (1.032 : ℝ) ^ 2 := by rw [hsq]; norm_num [a_R]
  have hnorm : ‖x‖ < 1.032 := (sq_lt_sq₀ (norm_nonneg _) (by norm_num)).mp hnum
  linarith only [hwidth', hdot, hnorm]

/-- Third-angle exclusion with the numerical parameters of the rational polygon. -/
lemma third_frame_contacts_R {M : Set Plane} (hM : IsOrbiform M) (hsub : M ⊆ regHex)
    {h : ℝ} {q₀ : Plane} (hh0 : 0 ≤ h) (hhγ : h < γ_R)
    (hplus : hexDev M (Real.pi / 6 + γ_R) < 0)
    (h'plus : hexDev (reflIso 0 '' centeredFrame M (Real.pi / 6 + h) q₀)
      (Real.pi / 6 + γ_R) < 0)
    (hsub' : reflIso 0 '' centeredFrame M (Real.pi / 6 + h) q₀ ⊆ regHex)
    {d b c d₁ b₁ c₁ : ℝ} (hC : HexContacts M d b c)
    (hC₁ : HexContacts (reflIso 0 '' centeredFrame M (Real.pi / 6 + h) q₀) d₁ b₁ c₁)
    (hd : d ≤ -0.12039) (hb : b ≤ -0.12039) (hd₁ : d₁ ≤ -0.12039) (hb₁ : b₁ ≤ -0.12039)
    (hp : supportFn M p_R ≤ 1 / 2)
    (hp' : supportFn (reflIso 0 '' centeredFrame M (Real.pi / 6 + h) q₀) p_R ≤ 1 / 2) :
    ∃ t q, centeredFrame M (-t) q ⊆ regHex ∧
      ∃ d₂ b₂ c₂, HexContacts (centeredFrame M (-t) q) d₂ b₂ c₂ ∧
      |d₂| < 0.115 ∧ |b₂| < 0.115 := by
  have hM' := (centeredFrame_orbiform hM (Real.pi / 6 + h) q₀).image_isometry (reflIso 0)
  refine third_frame_contacts hM hsub frame_gamma_double hh0 hhγ hplus h'plus hsub'
    hC hC₁ hd hb hd₁ hb₁ ?_ ?_ ?_
  · intro t ht
    exact frame_clockwise_estimates (by linarith only [ht.1, hhγ]) ht.2.le
  · intro t ht
    exact frame_clockwise_support hM hsub hp (by linarith only [ht.1, hhγ]) ht.2.le
  · intro t ht
    exact frame_clockwise_support hM' hsub' hp' (by linarith only [ht.1, hhγ]) ht.2.le

end C13b.ZG
