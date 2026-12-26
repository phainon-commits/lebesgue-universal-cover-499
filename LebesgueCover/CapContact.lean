module

public import LebesgueCover.CapNumerics

@[expose] public section

open Real Complex

namespace C13b.ZG

local notation "Wcap" => reflIso (2 * Real.pi / 3)

lemma lower_refl_re (z : Plane) : (Wcap z).re = -z.re / 2 - r3h * z.im := by
  have hc : Real.cos (2 * (2 * Real.pi / 3)) = -(1 / 2 : ℝ) := by
    rw [show 2 * (2 * Real.pi / 3) = Real.pi + Real.pi / 3 by ring,
      Real.cos_add, Real.cos_pi, Real.sin_pi, Real.cos_pi_div_three]
    ring
  have hs : Real.sin (2 * (2 * Real.pi / 3)) = -r3h := by
    rw [show 2 * (2 * Real.pi / 3) = Real.pi + Real.pi / 3 by ring,
      Real.sin_add, Real.cos_pi, Real.sin_pi, Real.sin_pi_div_three, r3h]
    ring
  simp only [reflIso_apply, Complex.mul_re, unitVec_re, unitVec_im, Complex.conj_re,
    Complex.conj_im, hc, hs]
  ring

lemma lower_refl_im (z : Plane) : (Wcap z).im = -r3h * z.re + z.im / 2 := by
  have hc : Real.cos (2 * (2 * Real.pi / 3)) = -(1 / 2 : ℝ) := by
    rw [show 2 * (2 * Real.pi / 3) = Real.pi + Real.pi / 3 by ring,
      Real.cos_add, Real.cos_pi, Real.sin_pi, Real.cos_pi_div_three]
    ring
  have hs : Real.sin (2 * (2 * Real.pi / 3)) = -r3h := by
    rw [show 2 * (2 * Real.pi / 3) = Real.pi + Real.pi / 3 by ring,
      Real.sin_add, Real.cos_pi, Real.sin_pi, Real.sin_pi_div_three, r3h]
    ring
  simp only [reflIso_apply, Complex.mul_im, unitVec_re, unitVec_im, Complex.conj_re,
    Complex.conj_im, hc, hs]
  ring

private lemma cap_r3h_sq : r3h ^ 2 = 3 / 4 := by
  unfold r3h
  rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  norm_num

lemma capB_reflect_e (z : Plane) : dot2 (-e0_R) (Wcap z) = dot2 e0_R z := by
  simp only [dot2, Complex.neg_re, Complex.neg_im, e0_R, lower_refl_re, lower_refl_im]
  ring_nf
  rw [cap_r3h_sq]
  ring

lemma capJB_reflect_e (z : Plane) : dot2 (Jvec (-e0_R)) (Wcap z) = -dot2 (Jvec e0_R) z := by
  simp only [dot2, Complex.neg_re, Complex.neg_im, e0_R, lower_refl_re, lower_refl_im,
    Jvec_re, Jvec_im]
  ring_nf
  rw [cap_r3h_sq]
  ring

lemma lower_refl_N (b : ℝ) : Wcap (N_R b) = capUp b := by
  apply Complex.ext
  · simp only [lower_refl_re, N_R, v_R, j_R, Jvec_re, Jvec_im, capUp, Complex.add_re,
      Complex.add_im, Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im]
    ring_nf
    rw [cap_r3h_sq]
    ring
  · simp only [lower_refl_im, N_R, v_R, j_R, Jvec_re, Jvec_im, capUp, Complex.add_re,
      Complex.add_im, Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im]
    ring_nf
    rw [cap_r3h_sq]
    ring

lemma capUe_proj : dot2 e0_R Ue_R = 1 / 2 - ε_R := dot2_e0_Ue

lemma capΔ_proj : dot2 e0_R capΔ = 2 * ε_R := by
  have hd : 0 < ε_R + capζ := by linarith only [CapCert.eps_pos, CapCert.ζ_gt]
  rw [capΔ, dot2_smul_right, dot2_sub_right, capUe_proj, capρ]
  have ht : dot2 e0_R Te_R - (1 / 2 - ε_R) = ε_R + capζ := by unfold capζ; ring
  rw [ht]
  exact div_mul_cancel₀ _ hd.ne'

lemma capZ_proj (s : ℝ) : dot2 e0_R (capZ s) = 1 / 2 - ε_R + 2 * ε_R * s := by
  rw [capZ, dot2_add_right, dot2_smul_right, capUe_proj, capΔ_proj]
  ring

lemma capZ_zero : capZ 0 = Ue_R := by simp [capZ]

lemma capZ_scale (u : ℝ) :
    capZ (u / capρ) = Ue_R + u • (Te_R - Ue_R) := by
  rw [capZ, capΔ, smul_smul, div_mul_cancel₀ _ CapCert.ρ_pos.ne']

lemma cap_ortho_sq {e : Plane} (he : ‖e‖ = 1) (z : Plane) :
    ‖z‖ ^ 2 = dot2 e z ^ 2 + dot2 (Jvec e) z ^ 2 := by
  have h := congrArg (fun x : ℝ => x ^ 2) he
  rw [Complex.sq_norm, Complex.normSq_apply] at h
  have h' : e.re ^ 2 + e.im ^ 2 = 1 := by nlinarith only [h]
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [dot2, Jvec_re, Jvec_im]
  linear_combination -(z.re ^ 2 + z.im ^ 2) * h'

lemma cap_pair_region {O : Set Plane} (hO : IsOrbiform O) {s t : ℝ}
    (_hs : 0 ≤ s) (_ht : 0 ≤ t) (hx : capZ s ∈ O) (hy : capZ t ∈ Wcap '' O) :
    s + t ≤ 1 ∧ t ≤ capBc - capdc * s ∧ s ≤ capBc - capdc * t := by
  have hy' : Wcap (capZ t) ∈ O := by
    obtain ⟨y, hy, he⟩ := hy
    rw [← he, lower_refl_invol]
    exact hy
  let v : Plane := capZ s - Wcap (capZ t)
  have hd : ‖v‖ ≤ 1 := norm_sub_le_one hO hx hy'
  have he : dot2 e0_R v = 1 - 2 * ε_R + 2 * ε_R * (s + t) := by
    simp only [v, dot2_sub_right]
    have hw := capB_reflect_e (capZ t)
    rw [dot2_neg_left] at hw
    linarith only [hw, capZ_proj s, capZ_proj t]
  have hj : dot2 (Jvec e0_R) v = dot2 (Jvec e0_R) capΔ * (s - t) := by
    simp only [v, dot2_sub_right]
    have hw : dot2 (Jvec e0_R) (Wcap (capZ t)) = dot2 (Jvec e0_R) (capZ t) := by
      have hneg : Jvec (-e0_R) = -Jvec e0_R := by
        apply Complex.ext <;> simp only [Jvec_re, Jvec_im, Complex.neg_im, Complex.neg_re]
      have heq := capJB_reflect_e (capZ t)
      rw [hneg, dot2_neg_left] at heq
      linarith only [heq]
    rw [hw]
    simp only [capZ, dot2_add_right, dot2_smul_right]
    ring
  have hn := (dot2_le_norm_of_unit norm_e0_R v).trans hd
  rw [he] at hn
  have hsum : s + t ≤ 1 := by
    by_contra! h
    nlinarith only [hn, mul_pos CapCert.eps_pos (sub_pos.mpr h)]
  have hsq : ‖v‖ ^ 2 ≤ 1 := by nlinarith only [hd, norm_nonneg v]
  rw [cap_ortho_sq norm_e0_R, he, hj] at hsq
  have hk : 4 * ε_R * capκ = dot2 (Jvec e0_R) capΔ ^ 2 := by
    unfold capκ
    field_simp [CapCert.eps_pos.ne']
  have hgap : 0 ≤ 4 * ε_R ^ 2 * (1 - s - t) ^ 2 :=
    mul_nonneg (by positivity) (sq_nonneg _)
  have hmul : 4 * ε_R * (s + t + capκ * (s - t) ^ 2) ≤ 4 * ε_R := by
    nlinarith only [hsq, hgap, congrArg (fun x : ℝ => x * (s - t) ^ 2) hk]
  have hcurve : s + t + capκ * (s - t) ^ 2 ≤ 1 := by
    exact le_of_mul_le_mul_left (by simpa using hmul) (mul_pos (by norm_num) CapCert.eps_pos)
  have hp : 0 < 1 + 2 * capκ := by linarith only [CapCert.κ_pos]
  have hline (i j : ℝ) (hh : i + j + capκ * (i - j) ^ 2 ≤ 1) :
      j ≤ capBc - capdc * i := by
    have htan : capκ * 0 ≤ capκ * (i - j + 1) ^ 2 :=
      mul_le_mul_of_nonneg_left (sq_nonneg _) CapCert.κ_pos.le
    have hb : (1 + 2 * capκ) * j ≤ 1 + capκ - (1 - 2 * capκ) * i := by
      nlinarith only [hh, htan]
    unfold capBc capdc
    rw [div_mul_eq_mul_div, ← sub_div, le_div_iff₀ hp]
    nlinarith only [hb]
  exact ⟨hsum, hline s t hcurve, hline t s (by nlinarith only [hcurve])⟩

lemma cap_pos_params {O : Set Plane} (hO : IsOrbiform O) {x y : Plane}
    (hx : x ∈ O) (hy : y ∈ Wcap '' O)
    {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hxu : x = Ue_R + u • (Te_R - Ue_R))
    (hyv : y = Ue_R + v • (Te_R - Ue_R)) :
    ∃ s t, s ∈ Set.Icc 0 capBc ∧ t ∈ Set.Icc 0 capBc ∧ x = capZ s ∧ y = capZ t ∧
      t ≤ capBc - capdc * s ∧ s ≤ capBc - capdc * t := by
  let s := u / capρ
  let t := v / capρ
  have hs : 0 ≤ s := div_nonneg hu CapCert.ρ_pos.le
  have ht : 0 ≤ t := div_nonneg hv CapCert.ρ_pos.le
  have hxs : x = capZ s := hxu.trans (capZ_scale u).symm
  have hyt : y = capZ t := hyv.trans (capZ_scale v).symm
  obtain ⟨_, hst, hts⟩ := cap_pair_region hO hs ht (hxs ▸ hx) (hyt ▸ hy)
  exact ⟨s, t, ⟨hs, by linarith only [hts, mul_nonneg CapCert.dc_pos.le ht]⟩,
    ⟨ht, by linarith only [hst, mul_nonneg CapCert.dc_pos.le hs]⟩, hxs, hyt, hst, hts⟩

private lemma cap_d_lower {O : Set Plane} (hO : IsOrbiform O) (hcut : LowerExit O)
    {d : ℝ} (hd : capUp d ∈ O) : -a_R ≤ d := by
  have h := (hO.dot2_le_supportFn p_R hd).trans hcut.2.2.1
  have hdiff : dot2 p_R (capUp d) = dot2 p_R Z_R + p_R.im * (d + a_R) := by
    simp only [dot2, capUp, Z_R]
    ring
  rw [hdiff, dot2_p_Z] at h
  by_contra! h'
  nlinarith only [h, mul_pos_of_neg_of_neg CapCert.p_im_neg (show d + a_R < 0 by linarith)]

private lemma cap_up_eq (d : ℝ) : capUp d = M_R d + u_R := by
  apply Complex.ext <;> norm_num [capUp, M_R, u_R]

private lemma capF_start : capF Ue_R = -a_R := by
  have hp : 0 ≤ 1 - prj_R ^ 2 :=
    nonneg_of_inIv (inIv_sub inIv_one (inIv_sq prj_in)) prj_rad_iv_nn
  have h := congrArg (fun x : ℝ => x ^ 2) (norm_Ue_sub_Z hp)
  rw [Complex.sq_norm, Complex.normSq_apply] at h
  simp only [Complex.sub_re, Complex.sub_im] at h
  have hs : capFRoot Ue_R ^ 2 = 1 - (1 / 2 - Ue_R.re) ^ 2 :=
    Real.sq_sqrt CapCert.startRad_pos.le
  have hr : capFRoot Ue_R = Z_R.im - Ue_R.im := by
    apply (sq_eq_sq₀ (show 0 ≤ capFRoot Ue_R from Real.sqrt_nonneg _)
      (sub_nonneg.mpr CapCert.start_below.le)).mp
    have hz : Z_R.re = 1 / 2 := rfl
    rw [hz] at h
    nlinarith only [hs, h]
  rw [capF, hr]
  have hz : Z_R.im = -a_R := rfl
  linarith only [hz]

private lemma cap_circle_tangent {d s : ℝ} {z : Plane}
    (hr : 0 < 1 - (1 / 2 - z.re) ^ 2) (hd : ‖capUp d - capZ s‖ ≤ 1) :
    d ≤ capF z + ((capZ s).im - z.im) +
      (1 / 2 - z.re) * ((capZ s).re - z.re) / capFRoot z := by
  let n : Plane := ⟨1 / 2 - z.re, capFRoot z⟩
  have hn : ‖n‖ = 1 := by
    have hs := Real.sq_sqrt hr.le
    have hsq : ‖n‖ ^ 2 = 1 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      change (1 / 2 - z.re) * (1 / 2 - z.re) + capFRoot z * capFRoot z = 1
      change capFRoot z ^ 2 = _ at hs
      nlinarith only [hs]
    nlinarith only [hsq, norm_nonneg n]
  have hproj := (dot2_le_norm_of_unit hn (capUp d - capZ s)).trans hd
  have hroot : 0 < capFRoot z := Real.sqrt_pos.mpr hr
  have hsq : capFRoot z ^ 2 = 1 - (1 / 2 - z.re) ^ 2 := Real.sq_sqrt hr.le
  simp only [n, dot2, capUp, Complex.sub_re, Complex.sub_im] at hproj
  suffices h : d - (capF z + ((capZ s).im - z.im)) ≤
      (1 / 2 - z.re) * ((capZ s).re - z.re) / capFRoot z by linarith only [h]
  rw [le_div_iff₀ hroot]
  unfold capF
  nlinarith only [hproj, hsq]

private lemma cap_circle_contact {d s r : ℝ}
    (hr : 0 < 1 - (1 / 2 - (capZ r).re) ^ 2) (hd : ‖capUp d - capZ s‖ ≤ 1) :
    d ≤ capF (capZ r) + capSlope (capZ r) * (s - r) := by
  have hp := cap_circle_tangent hr hd
  have hre : (capZ s).re - (capZ r).re = (s - r) * capΔ.re := by
    simp only [capZ, Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im]
    ring
  have him : (capZ s).im - (capZ r).im = (s - r) * capΔ.im := by
    simp only [capZ, Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im]
    ring
  rw [hre, him] at hp
  refine hp.trans (le_of_eq ?_)
  unfold capSlope
  ring

structure CapPair (O : Set Plane) where
  s : ℝ
  t : ℝ
  b : ℝ
  d : ℝ
  hs : s ∈ Set.Icc 0 capBc
  ht : t ∈ Set.Icc 0 capBc
  x_mem : capZ s ∈ O
  y_mem : capZ t ∈ Wcap '' O
  n_mem : N_R b ∈ O
  m_mem : M_R d ∈ O
  up_mem : capUp d ∈ O
  v_mem : N_R b + v_R ∈ O
  d_lower : -a_R ≤ d
  b_lower : -a_R ≤ b
  d_upper : d ≤ capD1
  b_upper : b ≤ capD1
  d_slope : d ≤ -a_R + capSlope Ue_R * s
  b_slope : capSlope (capZ capBc) * capdc * s ≤ capD1 - b

lemma CapPair.contacts_lt {O : Set Plane} (w : CapPair O) :
    w.d < -(12039 / 100000 : ℝ) ∧ w.b < -(12039 / 100000 : ℝ) :=
  ⟨w.d_upper.trans_lt CapCert.D1_upper, w.b_upper.trans_lt CapCert.D1_upper⟩

lemma DoubleLower.capPair {O : Set Plane} (h : DoubleLower O)
    (hO : IsOrbiform O) (hsub : O ⊆ regHex) : Nonempty (CapPair O) := by
  obtain ⟨x, hx, u, hu, hxu⟩ := h.1.1
  obtain ⟨y, hy, v, hv, hyv⟩ := h.2.1
  obtain ⟨s, t, hs, ht, hxs, hyt, hst, _⟩ := cap_pos_params hO hx hy hu.1 hv.1 hxu hyv
  obtain ⟨b, c, d, hb, _, hd, hdp, hbp, _⟩ := exists_support_params hO hsub
  rw [← cap_up_eq] at hdp
  have hbp' : capUp b ∈ Wcap '' O := ⟨N_R b, hb, lower_refl_N b⟩
  have hx' : capZ s ∈ O := hxs ▸ hx
  have hy' : capZ t ∈ Wcap '' O := hyt ▸ hy
  have hW := hO.image_isometry Wcap
  have hdu := norm_sub_le_one hO hdp hx'
  have hbu := norm_sub_le_one hW hbp' hy'
  have hde := cap_circle_contact CapCert.endRad_pos hdu
  have hbe := cap_circle_contact CapCert.endRad_pos hbu
  have hds : d ≤ -a_R + capSlope Ue_R * s := by
    have hz : 0 < 1 - (1 / 2 - (capZ 0).re) ^ 2 := by
      simpa only [capZ_zero] using CapCert.startRad_pos
    simpa only [capZ_zero, capF_start, sub_zero] using (cap_circle_contact hz hdu)
  have hdle : d ≤ capD1 := hde.trans (by
    change capD1 + capSlope (capZ capBc) * (s - capBc) ≤ capD1
    nlinarith only [mul_nonpos_of_nonneg_of_nonpos CapCert.slope1_pos.le (sub_nonpos.mpr hs.2)])
  have hble : b ≤ capD1 := hbe.trans (by
    change capD1 + capSlope (capZ capBc) * (t - capBc) ≤ capD1
    nlinarith only [mul_nonpos_of_nonneg_of_nonpos CapCert.slope1_pos.le (sub_nonpos.mpr ht.2)])
  have hbs : capSlope (capZ capBc) * capdc * s ≤ capD1 - b := by
    change b ≤ capD1 + capSlope (capZ capBc) * (t - capBc) at hbe
    have ht' : t - capBc ≤ -(capdc * s) := by linarith only [hst]
    nlinarith only [hbe, mul_le_mul_of_nonneg_left ht' CapCert.slope1_pos.le]
  exact ⟨⟨s, t, b, d, hs, ht, hx', hy', hb, hd, hdp, hbp,
    cap_d_lower hO h.1 hdp, cap_d_lower hW h.2 hbp', hdle, hble, hds, hbs⟩⟩

end C13b.ZG







