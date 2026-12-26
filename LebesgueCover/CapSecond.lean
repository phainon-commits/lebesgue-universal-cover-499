module

public import LebesgueCover.CapContact
public import LebesgueCover.AngleSelect

@[expose] public section

open Real Complex

namespace C13b.ZG

local notation "Wcap" => reflIso (2 * Real.pi / 3)

lemma capB_unitVec (h : ℝ) : capB h = unitVec (h + Real.pi / 6) := by
  rw [capB, rotIso_apply, e0_R_eq, ← unitVec_add_pi, unitVec_add_mul]
  congr 1
  ring

lemma capA_unitVec (h : ℝ) : capA h = unitVec (h + Real.pi / 2) := by
  have hI : (⟨0, 1⟩ : Plane) = unitVec (Real.pi / 2) := by
    apply Complex.ext <;> simp
  rw [capA, rotIso_apply, hI, unitVec_add_mul]

lemma capFdir_unitVec (h : ℝ) : capFdir h = unitVec (h + 5 * Real.pi / 6) := by
  rw [capFdir, rotIso_apply, f_R_eq, unitVec_add_mul]

lemma cap_norm_n : ‖Aminus_R‖ = 1 := by rw [Aminus_R_eq]; exact norm_unitVec _

lemma CapPair.n_tangent {O : Set Plane} (w : CapPair O) (hO : IsOrbiform O) {p : Plane}
    (hp : p ∈ O) (hpn : 1 / 2 ≤ dot2 Aminus_R p) :
    capQm + capC * (capD1 - w.b) ≤ dot2 (Jvec Aminus_R) p := by
  let n := Aminus_R
  let jn := Jvec n
  let u : Plane := capGap • n - capQRoot • jn
  have hn : ‖n‖ = 1 := cap_norm_n
  have he : dot2 n n = 1 := by rw [dot2_self, hn]; norm_num
  have hj : dot2 jn n = 0 := dot2_Jvec_self n
  have hnj : dot2 n jn = 0 := by rw [dot2_comm]; exact hj
  have hjj : dot2 jn jn = 1 := by rw [dot2_Jvec_Jvec]; exact he
  have hq : 0 < capQRoot := Real.sqrt_pos.mpr CapCert.qRad_pos
  have hsq : capQRoot ^ 2 = 1 - capGap ^ 2 := Real.sq_sqrt CapCert.qRad_pos.le
  have hu : ‖u‖ = 1 := by
    have hpow : ‖u‖ ^ 2 = 1 := by
      rw [← dot2_self]
      simp only [u, dot2_sub_left, dot2_sub_right, dot2_smul_left, dot2_smul_right,
        hj, hnj, hjj, he]
      nlinarith only [hsq]
    nlinarith only [hpow, norm_nonneg u]
  have hpj := (dot2_le_norm_of_unit hu (p - N_R w.b)).trans (norm_sub_le_one hO hp w.n_mem)
  simp only [u, dot2_sub_left, dot2_smul_left, dot2_sub_right] at hpj
  have hgb : dot2 n (N_R w.b) =
      dot2 n (N_R capD1) + (w.b - capD1) * dot2 n j_R := by
    simp only [N_R, dot2_add_right, dot2_smul_right]
    ring
  have hjb : dot2 jn (N_R w.b) =
      dot2 jn (N_R capD1) + (w.b - capD1) * dot2 jn j_R := by
    simp only [N_R, dot2_add_right, dot2_smul_right]
    ring
  rw [hgb, hjb] at hpj
  have hgap : dot2 n (N_R capD1) = 1 / 2 - capGap := by
    change dot2 Aminus_R (N_R capD1) = 1 / 2 - capGap
    unfold capGap
    ring
  have hqmin : dot2 jn (N_R capD1) = capQm + capQRoot := by
    change dot2 (Jvec Aminus_R) (N_R capD1) = capQm + capQRoot
    unfold capQm
    ring
  rw [hgap, hqmin] at hpj
  have hC : capQRoot * capC = capGap * dot2 n j_R - capQRoot * dot2 jn j_R := by
    change capQRoot * capC = capGap * dot2 Aminus_R j_R -
      capQRoot * dot2 (Jvec Aminus_R) j_R
    unfold capC
    field_simp [hq.ne']
  have hrad : 0 ≤ capGap * (dot2 n p - 1 / 2) :=
    mul_nonneg CapCert.gap_pos.le (sub_nonneg.mpr hpn)
  apply le_of_mul_le_mul_left _ hq
  change capQRoot * (capQm + capC * (capD1 - w.b)) ≤ capQRoot * dot2 jn p
  nlinarith only [hpj, hsq, hrad, congrArg (fun x : ℝ => x * (capD1 - w.b)) hC]

lemma CapPair.support_A_lower {O : Set Plane} (w : CapPair O) (hO : IsOrbiform O)
    (hLower : LowerExit O) (h : ℝ)
    (hn : 0 ≤ dot2 (capA h) Aminus_R) (hj : 0 ≤ dot2 (capA h) (Jvec Aminus_R)) :
    dot2 (capA h) capY + dot2 (capA h) (Jvec Aminus_R) * capC * (capD1 - w.b)
      ≤ supportFn O (capA h) := by
  obtain ⟨p, hp, hpn, _⟩ := hO.exists_support_point Aminus_R
  have hp1 : 1 / 2 ≤ dot2 Aminus_R p := by rw [hpn]; exact hLower.2.1
  have hjp := w.n_tangent hO hp hp1
  have hpp := hO.dot2_le_supportFn (capA h) hp
  have hdecomp : dot2 (capA h) p =
      dot2 Aminus_R p * dot2 (capA h) Aminus_R +
      dot2 (Jvec Aminus_R) p * dot2 (capA h) (Jvec Aminus_R) := by
    conv_lhs => rw [ortho_decomp cap_norm_n p]
    rw [dot2_add_right, dot2_smul_right, dot2_smul_right]
  rw [hdecomp] at hpp
  simp only [capY, dot2_add_right, dot2_smul_right]
  nlinarith only [hpp, mul_le_mul_of_nonneg_right hp1 hn, mul_le_mul_of_nonneg_right hjp hj]

lemma CapPair.ntan_pos {O : Set Plane} (w : CapPair O) (hO : IsOrbiform O)
    (hLower : LowerExit O) {p : Plane} (hp : p ∈ O)
    (hpn : dot2 Aminus_R p = supportFn O Aminus_R) :
    0 < dot2 (Jvec Aminus_R) p := by
  have hp1 : 1 / 2 ≤ dot2 Aminus_R p := by rw [hpn]; exact hLower.2.1
  have h := w.n_tangent hO hp hp1
  linarith only [h, CapCert.qm_pos, mul_nonneg CapCert.c_pos.le (sub_nonneg.mpr w.b_upper)]

lemma capB_decomp (h : ℝ) : capB h = capLam h • capP1 + capMu h • capP2 := by
  have hdet : capDet = capP1.re * capP2.im - capP1.im * capP2.re := rfl
  apply Complex.ext <;>
    simp only [capLam, capMu, Complex.add_re, Complex.add_im, Complex.real_smul,
      Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, cross2] <;>
    field_simp [CapCert.det_pos.ne'] <;> rw [hdet] <;> ring

private lemma capN_diff (b : ℝ) : N_R b - N_R capD1 = (b - capD1) • j_R := by
  apply Complex.ext <;> simp only [N_R, Complex.add_re, Complex.add_im, Complex.sub_re,
    Complex.sub_im, Complex.smul_re, Complex.smul_im, smul_eq_mul] <;> ring

lemma CapPair.support_B_upper {O : Set Plane} (w : CapPair O) (hO : IsOrbiform O)
    (h : ℝ) (hl : 0 ≤ capLam h) (hm : 0 ≤ capMu h) :
    supportFn O (capB h) ≤ dot2 (capB h) capP + capLam h * w.s * dot2 capP1 capΔ +
      capMu h * (w.b - capD1) * dot2 capP2 j_R := by
  have h1 : ‖capP1‖ = 1 := norm_meetR_left CapCert.meet_sq_pos CapCert.meet_rad_nonneg
  have h2 : ‖capP2‖ = 1 := norm_meetR_right CapCert.meet_sq_pos CapCert.meet_rad_nonneg
  have h11 : dot2 capP1 capP1 = 1 := by rw [dot2_self, h1]; norm_num
  have h22 : dot2 capP2 capP2 = 1 := by rw [dot2_self, h2]; norm_num
  apply (hO.supportFn_le_iff _ _).mpr
  intro p hp
  have hp1 := (dot2_le_norm_of_unit h1 _).trans (norm_sub_le_one hO hp w.x_mem)
  have hp2 := (dot2_le_norm_of_unit h2 _).trans (norm_sub_le_one hO hp w.n_mem)
  have hpa : dot2 capP1 (p - capP) ≤ w.s * dot2 capP1 capΔ := by
    rw [dot2_sub_right, capZ, dot2_add_right, dot2_smul_right] at hp1
    change dot2 capP1 (capP - Ue_R) = 1 at h11
    rw [dot2_sub_right] at h11 ⊢
    linarith only [hp1, h11]
  have hpb : dot2 capP2 (p - capP) ≤ (w.b - capD1) * dot2 capP2 j_R := by
    have hab : dot2 capP2 (N_R w.b - N_R capD1) = (w.b - capD1) * dot2 capP2 j_R := by
      rw [capN_diff, dot2_smul_right]
    change dot2 capP2 (capP - N_R capD1) = 1 at h22
    rw [dot2_sub_right] at h22 hab hp2 ⊢
    linarith only [hp2, h22, hab]
  have hsum : dot2 (capB h) (p - capP) ≤ capLam h * w.s * dot2 capP1 capΔ +
      capMu h * (w.b - capD1) * dot2 capP2 j_R := by
    conv_lhs => rw [capB_decomp h]
    rw [dot2_add_left, dot2_smul_left, dot2_smul_left]
    nlinarith only [mul_le_mul_of_nonneg_left hpa hl, mul_le_mul_of_nonneg_left hpb hm]
  rw [dot2_sub_right] at hsum
  linarith only [hsum]

lemma hexDev_lower_reflect {O : Set Plane} (hO : IsOrbiform O) (t : ℝ) :
    hexDev (Wcap '' O) t = hexDev O (2 * Real.pi / 3 - t) := by
  unfold hexDev
  rw [hO.hAng_refl, hO.hAng_refl, hO.hAng_refl,
    show 2 * (2 * Real.pi / 3) - t = 2 * Real.pi / 3 - t + 2 * Real.pi / 3 by ring,
    show 2 * (2 * Real.pi / 3) - (t + Real.pi / 3) = 2 * Real.pi / 3 - t + Real.pi / 3 by ring,
    show 2 * (2 * Real.pi / 3) - (t + 2 * Real.pi / 3) = 2 * Real.pi / 3 - t by ring]
  ring

lemma hexDev_lower_formula {O : Set Plane} (hO : IsOrbiform O) (h : ℝ) :
    hexDev (Wcap '' O) (Real.pi / 6 - h) =
      supportFn O (-capB h) + supportFn O (-capFdir h) + supportFn O (capA h) - 3 / 2 := by
  rw [hexDev_lower_reflect hO]
  unfold hexDev hAng
  rw [show 2 * Real.pi / 3 - (Real.pi / 6 - h) = h + Real.pi / 2 by ring,
    show h + Real.pi / 2 + Real.pi / 3 = h + 5 * Real.pi / 6 by ring,
    show h + Real.pi / 2 + 2 * Real.pi / 3 = (h + Real.pi / 6) + Real.pi by ring,
    unitVec_add_pi, ← capA_unitVec, ← capFdir_unitVec, ← capB_unitVec]
  have hf : ‖capFdir h‖ = 1 := by rw [capFdir_unitVec]; exact norm_unitVec _
  linarith only [hO.constant_width hf]

lemma DoubleLower.second_angle_reflect_pos {O : Set Plane} (h : DoubleLower O)
    (hO : IsOrbiform O) (hsub : O ⊆ regHex) :
    0 < hexDev (Wcap '' O) (Real.pi / 6 - γ_R) := by
  obtain ⟨w⟩ := h.capPair hO hsub
  have hA := w.support_A_lower hO h.1 γ_R CapCert.a_gamma_n_pos.le CapCert.a_gamma_Jn_pos.le
  have hB := w.support_B_upper hO γ_R CapCert.lam_gamma_pos.le CapCert.mu_gamma_pos.le
  have hF := hO.dot2_le_supportFn (-capFdir γ_R) w.up_mem
  have hFc : dot2 (capFdir γ_R) (capUp w.d) =
      dot2 (capFdir γ_R) Z_R + (capFdir γ_R).im * (w.d + a_R) := by
    simp only [dot2, capUp, Z_R]
    ring
  rw [dot2_neg_left, hFc] at hF
  have hBn : ‖capB γ_R‖ = 1 := by rw [capB_unitVec]; exact norm_unitVec _
  have hBw := hO.constant_width hBn
  have hds : w.d + a_R ≤ capSlope Ue_R * w.s := by linarith only [w.d_slope]
  have hF' := mul_le_mul_of_nonneg_left hds CapCert.f_gamma_im_pos.le
  have hC := mul_le_mul_of_nonneg_left w.b_slope CapCert.ca_pos.le
  unfold capCA at hC
  have hlow : capL0 + capM0 * w.s ≤ hexDev (Wcap '' O) (Real.pi / 6 - γ_R) := by
    rw [hexDev_lower_formula hO]
    unfold capL0 capM0 capCA
    nlinarith only [hA, hB, hF, hBw, hF', hC]
  exact (add_pos_of_pos_of_nonneg CapCert.l0_pos (mul_nonneg CapCert.m0_pos.le w.hs.1)).trans_le hlow

lemma lower_refl_regHex {z : Plane} (hz : z ∈ regHex) : Wcap z ∈ regHex := by
  have h := reflIso_k_pi_div_six_regHex (4 : ℤ) hz
  have he : ((4 : ℤ) : ℝ) * (Real.pi / 6) = 2 * Real.pi / 3 := by norm_num; ring
  rwa [he] at h

lemma DoubleLower.second_angle_signs {O : Set Plane} (h : DoubleLower O) (hO : IsOrbiform O)
    (hsub : O ⊆ regHex) :
    0 < hexDev O (Real.pi / 6 - γ_R) ∧ hexDev O (Real.pi / 6 + γ_R) < 0 := by
  have hW := hO.image_isometry Wcap
  have hWsub : Wcap '' O ⊆ regHex := by
    rintro _ ⟨z, hz, rfl⟩
    exact lower_refl_regHex (hsub hz)
  have hfirst := h.reflect.second_angle_reflect_pos hW hWsub
  rw [lower_refl_image_image] at hfirst
  have hsecond := h.second_angle_reflect_pos hO hsub
  rw [hexDev_lower_reflect hO,
    show 2 * Real.pi / 3 - (Real.pi / 6 - γ_R) = (Real.pi / 6 + γ_R) + Real.pi / 3 by ring,
    IsOrbiform.hexDev_antiperiodic hO] at hsecond
  exact ⟨hfirst, neg_pos.mp hsecond⟩

end C13b.ZG




