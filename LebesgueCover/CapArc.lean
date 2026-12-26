module

public import LebesgueCover.CapSecond

@[expose] public section

open Real Complex

namespace C13b.ZG

local notation "Wcap" => reflIso (2 * Real.pi / 3)

lemma cap_gamma_pos : 0 < γ_R := by
  unfold γ_R
  exact mul_pos two_pos (Real.arctan_pos.mpr (by norm_num))

lemma cap_gamma_lt_pi : γ_R < Real.pi := by
  unfold γ_R
  linarith only [Real.arctan_lt_pi_div_two (5371 / 100000 : ℝ)]

private noncomputable def capH (a b h : ℝ) : ℝ := a * Real.cos h + b * Real.sin h

private lemma capH_ge {a b c h : ℝ} (hc : 0 ≤ c) (hh : h ∈ Set.Icc 0 γ_R)
    (h0 : c ≤ a) (hγ : c ≤ capH a b γ_R) : c ≤ capH a b h := by
  have hg := Real.sin_pos_of_pos_of_lt_pi cap_gamma_pos cap_gamma_lt_pi
  have hs := Real.sin_nonneg_of_nonneg_of_le_pi hh.1 (hh.2.trans cap_gamma_lt_pi.le)
  have ht := Real.sin_nonneg_of_nonneg_of_le_pi (sub_nonneg.mpr hh.2)
    (by linarith only [hh.1, cap_gamma_lt_pi])
  have hsum : Real.sin γ_R ≤ Real.sin (γ_R - h) + Real.sin h := by
    have he : Real.sin γ_R =
        Real.sin (γ_R - h) * Real.cos h + Real.sin h * Real.cos (γ_R - h) := by
      conv_lhs => rw [show γ_R = (γ_R - h) + h by ring, Real.sin_add]
      ring
    rw [he]
    nlinarith only [mul_le_mul_of_nonneg_left (Real.cos_le_one h) ht,
      mul_le_mul_of_nonneg_left (Real.cos_le_one (γ_R - h)) hs]
  have hinterp : Real.sin γ_R * capH a b h =
      Real.sin (γ_R - h) * a + Real.sin h * capH a b γ_R := by
    unfold capH
    rw [Real.sin_sub]
    ring
  apply le_of_mul_le_mul_left _ hg
  rw [hinterp]
  nlinarith only [mul_le_mul_of_nonneg_left h0 ht, mul_le_mul_of_nonneg_left hγ hs,
    mul_le_mul_of_nonneg_left hsum hc]

private lemma capH_gt {a b c h : ℝ} (hc : 0 ≤ c) (hh : h ∈ Set.Icc 0 γ_R)
    (h0 : c < a) (hγ : c < capH a b γ_R) : c < capH a b h := by
  let m := min a (capH a b γ_R)
  have hcm : c < m := lt_min h0 hγ
  exact hcm.trans_le (capH_ge (hc.trans hcm.le) hh (min_le_left _ _) (min_le_right _ _))

private lemma capH_mono {a b s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ γ_R)
    (h0 : 0 ≤ b) (hg : 0 ≤ capH b (-a) γ_R) : capH a b s ≤ capH a b t := by
  let m := (s + t) / 2
  let d := (t - s) / 2
  have hm : m ∈ Set.Icc 0 γ_R := ⟨by dsimp [m]; linarith, by dsimp [m]; linarith⟩
  have hd : 0 ≤ Real.sin d := Real.sin_nonneg_of_nonneg_of_le_pi
    (by dsimp [d]; linarith) (by dsimp [d]; linarith only [hs, ht, cap_gamma_lt_pi, Real.pi_pos])
  have hdiff : capH a b t - capH a b s = 2 * Real.sin d * capH b (-a) m := by
    have hL : t = m + d := by dsimp [m, d]; ring
    have hR : s = m - d := by dsimp [m, d]; ring
    rw [hL, hR]
    simp only [capH, Real.cos_add, Real.cos_sub, Real.sin_add, Real.sin_sub]
    ring
  apply sub_nonneg.mp
  rw [hdiff]
  exact mul_nonneg (mul_nonneg two_pos.le hd) (capH_ge le_rfl hm h0 hg)

private lemma capH_dot (v z : Plane) (h : ℝ) :
    dot2 (rotIso h v) z = capH (dot2 v z) (dot2 (Jvec v) z) h := by
  simp only [capH, rotIso_apply, dot2, Complex.mul_re, Complex.mul_im, unitVec_re, unitVec_im,
    Jvec_re, Jvec_im]
  ring

private lemma capH_dot_tan (v z : Plane) (h : ℝ) :
    dot2 (Jvec (rotIso h v)) z = capH (dot2 (Jvec v) z) (-dot2 v z) h := by
  simp only [capH, rotIso_apply, dot2, Complex.mul_re, Complex.mul_im, unitVec_re, unitVec_im,
    Jvec_re, Jvec_im]
  ring

private lemma capH_cross_left (v z : Plane) (h : ℝ) :
    cross2 (rotIso h v) z = capH (cross2 v z) (cross2 (Jvec v) z) h := by
  simp only [capH, rotIso_apply, cross2, Complex.mul_re, Complex.mul_im, unitVec_re, unitVec_im,
    Jvec_re, Jvec_im]
  ring

private lemma capH_cross_right (v z : Plane) (h : ℝ) :
    cross2 z (rotIso h v) = capH (cross2 z v) (dot2 z v) h := by
  simp only [capH, rotIso_apply, cross2, dot2, Complex.mul_re, Complex.mul_im, unitVec_re, unitVec_im]
  ring

private lemma capH_cross_right_tan (v z : Plane) (h : ℝ) :
    dot2 z (rotIso h v) = capH (dot2 z v) (-cross2 z v) h := by
  simp only [capH, rotIso_apply, cross2, dot2, Complex.mul_re, Complex.mul_im, unitVec_re, unitVec_im]
  ring

private lemma capH_im (v : Plane) (h : ℝ) :
    (rotIso h v).im = capH v.im v.re h := by
  simp only [capH, rotIso_apply, Complex.mul_im, unitVec_re, unitVec_im]
  ring

lemma capA_dot_n_pos {h : ℝ} (hh : h ∈ Set.Icc 0 γ_R) : 0 < dot2 (capA h) Aminus_R := by
  rw [capA, capH_dot]
  have hg := CapCert.a_gamma_n_pos
  rw [capA, capH_dot] at hg
  exact capH_gt le_rfl hh CapCert.a_base_n_pos hg

lemma capA_dot_Jn_pos {h : ℝ} (hh : h ∈ Set.Icc 0 γ_R) :
    0 < dot2 (capA h) (Jvec Aminus_R) := by
  rw [capA, capH_dot]
  have hg := CapCert.a_gamma_Jn_pos
  rw [capA, capH_dot] at hg
  exact capH_gt le_rfl hh CapCert.a_base_Jn_pos hg

lemma capFdir_im_pos {h : ℝ} (hh : h ∈ Set.Icc 0 γ_R) : 0 < (capFdir h).im := by
  rw [capFdir, capH_im]
  have hg := CapCert.f_gamma_im_pos
  rw [capFdir, capH_im] at hg
  exact capH_gt le_rfl hh (by norm_num [f_R]) hg

lemma capLam_pos {h : ℝ} (hh : h ∈ Set.Icc 0 γ_R) : 0 < capLam h := by
  apply div_pos _ CapCert.det_pos
  rw [capB, capH_cross_left]
  have hg := CapCert.lam_gamma_num_pos
  rw [capB, capH_cross_left] at hg
  exact capH_gt le_rfl hh CapCert.lam_base_num_pos hg

lemma capMu_pos {h : ℝ} (hh : h ∈ Set.Icc 0 γ_R) : 0 < capMu h := by
  apply div_pos _ CapCert.det_pos
  rw [capB, capH_cross_right]
  have hg := CapCert.mu_gamma_num_pos
  rw [capB, capH_cross_right] at hg
  exact capH_gt le_rfl hh CapCert.mu_base_num_pos hg

lemma capMu_lt {h : ℝ} (hh : h ∈ Set.Icc 0 γ_R) : capMu h < (23 / 100 : ℝ) := by
  refine lt_of_le_of_lt ?_ CapCert.mu_gamma_lt
  unfold capMu
  apply div_le_div_of_nonneg_right _ CapCert.det_pos.le
  simp only [capB, capH_cross_right]
  apply capH_mono hh.1 hh.2 le_rfl CapCert.mu_base_tan_pos.le
  simpa only [capB, capH_cross_right_tan] using CapCert.mu_gamma_tan_pos.le

lemma capA_Y_lower {h : ℝ} (hh : h ∈ Set.Icc 0 γ_R) :
    (5017 / 10000 : ℝ) < dot2 (capA h) capY := by
  rw [capA, capH_dot]
  have hg := CapCert.a_gamma_support_gt
  rw [capA, capH_dot] at hg
  exact capH_gt (by norm_num) hh CapCert.a_base_support_gt hg

lemma capB_P_upper {h : ℝ} (hh : h ∈ Set.Icc 0 γ_R) :
    dot2 (capB h) capP < (5118 / 10000 : ℝ) := by
  refine lt_of_le_of_lt ?_ CapCert.b_gamma_support_lt
  simp only [capB, capH_dot]
  apply capH_mono hh.1 hh.2 le_rfl CapCert.b_base_tan_pos.le
  simpa only [capB, capH_dot_tan] using CapCert.b_gamma_tan_pos.le

lemma capF_center_upper {h : ℝ} (hh : h ∈ Set.Icc 0 γ_R) :
    1 / 2 + dot2 (capFdir h) (capUp capD1) < (7 / 1000 : ℝ) := by
  let z := capUp capD1
  let a := dot2 f_R z
  let b := dot2 (Jvec f_R) z
  have hg : 0 ≤ capH (-b) (-(-a)) γ_R := by
    have he : capH (-b) (-(-a)) γ_R = -dot2 (Jvec (capFdir γ_R)) z := by
      rw [capFdir, capH_dot_tan]
      unfold capH a b
      ring
    exact he.symm ▸ (neg_nonneg.mpr CapCert.f_gamma_tan_neg.le)
  have hm := capH_mono (a := -a) (b := -b) (s := 0) (t := h)
    le_rfl hh.1 hh.2 (neg_nonneg.mpr CapCert.f_base_tan_neg.le) hg
  have hF : dot2 (capFdir h) z ≤ a := by
    rw [capFdir, capH_dot]
    change capH a b h ≤ a
    simp only [capH, Real.cos_zero, Real.sin_zero, mul_one, mul_zero, add_zero] at hm ⊢
    linarith only [hm]
  exact lt_of_le_of_lt (add_le_add_right hF _) CapCert.f_base_support_lt

private lemma capZ_dot_lower {v : Plane} {s c : ℝ} (hs : s ∈ Set.Icc 0 capBc)
    (h0 : c ≤ dot2 v Ue_R) (h1 : c ≤ dot2 v (capZ capBc)) :
    c ≤ dot2 v (capZ s) := by
  have hs₀ : 0 ≤ s / capBc := div_nonneg hs.1 CapCert.Bc_pos.le
  have hs₁ : 0 ≤ 1 - s / capBc := sub_nonneg.mpr ((div_le_one CapCert.Bc_pos).mpr hs.2)
  have happ : dot2 v (capZ s) =
      (1 - s / capBc) * dot2 v Ue_R + s / capBc * dot2 v (capZ capBc) := by
    simp only [capZ, dot2_add_right, dot2_smul_right]
    field_simp [CapCert.Bc_pos.ne']
    ring
  rw [happ]
  nlinarith only [mul_le_mul_of_nonneg_left h0 hs₁, mul_le_mul_of_nonneg_left h1 hs₀]

lemma cap_rotated_projection {s h : ℝ} (hs : s ∈ Set.Icc 0 capBc)
    (hh : h ∈ Set.Icc 0 γ_R) :
    1 / 2 - ε_R ≤ dot2 e0_R (capZ s) * Real.cos h - dot2 (Jvec e0_R) (capZ s) * Real.sin h := by
  have hproj (z : Plane) : dot2 (rotIso (-h) e0_R) z =
      dot2 e0_R z * Real.cos h - dot2 (Jvec e0_R) z * Real.sin h := by
    simp only [capH_dot, capH, Real.cos_neg, Real.sin_neg]
    ring
  have hstart : 1 / 2 - ε_R ≤ capH (dot2 e0_R Ue_R) (-dot2 (Jvec e0_R) Ue_R) h := by
    apply capH_ge CapCert.eps_small.le hh (le_of_eq capUe_proj.symm)
    simpa only [capH, neg_mul, sub_eq_add_neg] using CapCert.rotated_gamma_start_gt.le
  have hend : 1 / 2 - ε_R ≤ capH (dot2 e0_R (capZ capBc))
      (-dot2 (Jvec e0_R) (capZ capBc)) h := by
    apply capH_ge CapCert.eps_small.le hh
    · rw [capZ_proj]
      linarith only [mul_nonneg (mul_nonneg two_pos.le CapCert.eps_pos.le) CapCert.Bc_pos.le]
    · simpa only [capH, neg_mul, sub_eq_add_neg] using CapCert.rotated_gamma_end_gt.le
  rw [← hproj]
  apply capZ_dot_lower hs
  · simpa only [hproj, capH, neg_mul, sub_eq_add_neg] using hstart
  · simpa only [hproj, capH, neg_mul, sub_eq_add_neg] using hend

lemma DoubleLower.chord_projection {O : Set Plane} (h : DoubleLower O) (hO : IsOrbiform O)
    {x : Plane} (hx : x ∈ O) {u a : ℝ} (hu : 0 ≤ u)
    (hxu : x = Ue_R + u • (Te_R - Ue_R)) (ha : a ∈ Set.Icc 0 γ_R) :
    1 / 2 - ε_R ≤ dot2 e0_R x * Real.cos a - dot2 (Jvec e0_R) x * Real.sin a := by
  obtain ⟨y, hy, v, hv, hyv⟩ := h.2.1
  obtain ⟨s, t, hs, _, hxs, _, _, _⟩ := cap_pos_params hO hx hy hu hv.1 hxu hyv
  rw [hxs]
  exact cap_rotated_projection hs ha

lemma CapPair.support_B_lower {O : Set Plane} (w : CapPair O) (hO : IsOrbiform O)
    {h : ℝ} (hh : h ∈ Set.Icc 0 γ_R) :
    1 / 2 - ε_R ≤ supportFn O (capB h) := by
  have hy' : Wcap (capZ w.t) ∈ O := by
    obtain ⟨p, hp, he⟩ := w.y_mem
    rw [← he, lower_refl_invol]
    exact hp
  refine (cap_rotated_projection w.ht hh).trans ?_
  have he : dot2 (capB h) (Wcap (capZ w.t)) =
      dot2 e0_R (capZ w.t) * Real.cos h - dot2 (Jvec e0_R) (capZ w.t) * Real.sin h := by
    rw [capB, capH_dot, capB_reflect_e, capJB_reflect_e]
    unfold capH
    ring
  rw [← he]
  exact hO.dot2_le_supportFn _ hy'

lemma CapPair.support_bounds {O : Set Plane} (w : CapPair O) (hO : IsOrbiform O)
    (hLower : LowerExit O) {h : ℝ} (hh : h ∈ Set.Icc 0 γ_R) :
    (17 / 10000 : ℝ) < supportFn O (capA h) - 1 / 2 ∧
    -ε_R ≤ supportFn O (capB h) - 1 / 2 ∧
    supportFn O (capFdir h) - 1 / 2 < (7 / 1000 : ℝ) ∧
    supportFn O (capB h) - 1 / 2 < (12 / 1000 : ℝ) := by
  have hAm := w.support_A_lower hO hLower h (capA_dot_n_pos hh).le (capA_dot_Jn_pos hh).le
  have hAY := capA_Y_lower hh
  have hAterm := mul_nonneg (mul_nonneg (capA_dot_Jn_pos hh).le CapCert.c_pos.le)
    (sub_nonneg.mpr w.b_upper)
  have hBbound := w.support_B_lower hO hh
  have hF : supportFn O (capFdir h) ≤ 1 + dot2 (capFdir h) (capUp capD1) := by
    apply (hO.supportFn_le_iff _ _).mpr
    intro p hp
    have hn : ‖capFdir h‖ = 1 := by rw [capFdir_unitVec]; exact norm_unitVec _
    have hj := (dot2_le_norm_of_unit hn _).trans (norm_sub_le_one hO hp w.up_mem)
    rw [dot2_sub_right] at hj
    have he : dot2 (capFdir h) (capUp w.d) ≤ dot2 (capFdir h) (capUp capD1) := by
      simp only [dot2, capUp]
      linarith only [mul_le_mul_of_nonneg_left w.d_upper (capFdir_im_pos hh).le]
    linarith only [hj, he]
  have hF' := capF_center_upper hh
  have hm := w.support_B_upper hO h (capLam_pos hh).le (capMu_pos hh).le
  have h1 := mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (capLam_pos hh).le w.hs.1)
    CapCert.disc_Δ_neg.le
  have h2 : capD1 - w.b ≤ 5 / 1000 := by linarith only [CapCert.D1_add_a_lt, w.b_lower]
  have he : capMu h * (w.b - capD1) * dot2 capP2 j_R ≤
      (23 / 100 : ℝ) * (5 / 1000) * (15 / 1000) := by
    have hp : 0 ≤ capD1 - w.b := sub_nonneg.mpr w.b_upper
    have hq : 0 ≤ -dot2 capP2 j_R := neg_nonneg.mpr CapCert.disc_j_neg.le
    have hx : -dot2 capP2 j_R ≤ 15 / 1000 := by linarith only [CapCert.disc_j_lower]
    have hh' := mul_le_mul (capMu_lt hh).le h2 hp (by norm_num : 0 ≤ (23 / 100 : ℝ))
    have hh'' := mul_le_mul hh' hx hq (by norm_num : 0 ≤ (23 / 100 : ℝ) * (5 / 1000))
    nlinarith only [hh'']
  have h3 := capB_P_upper hh
  exact ⟨by linarith only [hAm, hAY, hAterm], by linarith only [hBbound],
    by linarith only [hF, hF'], by linarith only [hm, h1, he, h3]⟩

lemma CapPair.B0tan_pos {O : Set Plane} (w : CapPair O) (hO : IsOrbiform O)
    {p : Plane} (hp : p ∈ O) (hps : dot2 (-e0_R) p = supportFn O (-e0_R)) :
    0 < dot2 (Jvec (-e0_R)) p := by
  let B := -e0_R
  let y := Wcap (capZ w.t)
  have hB : ‖B‖ = 1 := by rw [show B = -e0_R by rfl, norm_neg, norm_e0_R]
  have hBB : dot2 B B = 1 := by rw [dot2_self, hB]; norm_num
  have hy : y ∈ O := by
    obtain ⟨q, hq, hqy⟩ := w.y_mem
    change Wcap (capZ w.t) ∈ O
    rw [← hqy, lower_refl_invol]
    exact hq
  have hOpp : p - B ∈ O := hO.sub_unit_mem_of_support hB hp (fun q hq => by
    change dot2 (-e0_R) q ≤ dot2 (-e0_R) p
    rw [hps]
    exact hO.dot2_le_supportFn _ hq)
  have hx_proj : dot2 B (capZ w.s) ≤ -(1 / 2 - ε_R) := by
    change dot2 (-e0_R) (capZ w.s) ≤ _
    rw [dot2_neg_left, capZ_proj]
    linarith only [mul_nonneg (mul_nonneg two_pos.le CapCert.eps_pos.le) w.hs.1]
  have hy_proj : 1 / 2 - ε_R ≤ dot2 B y := by
    change 1 / 2 - ε_R ≤ dot2 (-e0_R) (Wcap (capZ w.t))
    rw [capB_reflect_e, capZ_proj]
    linarith only [mul_nonneg (mul_nonneg two_pos.le CapCert.eps_pos.le) w.ht.1]
  have hpp := (dot2_le_norm_of_unit hB (p - capZ w.s)).trans
    (norm_sub_le_one hO hp w.x_mem)
  rw [dot2_sub_right] at hpp
  let z := y - (p - B)
  have hz : ‖z‖ ≤ 1 := norm_sub_le_one hO hy hOpp
  have hzrad : 1 - 2 * ε_R ≤ dot2 B z := by
    simp only [z, dot2_sub_right, hBB]
    linarith only [hpp, hx_proj, hy_proj]
  have hzsq : dot2 B z ^ 2 + dot2 (Jvec B) z ^ 2 ≤ 1 := by
    rw [← cap_ortho_sq hB]
    nlinarith only [hz, norm_nonneg z]
  have hnonneg : 0 ≤ 1 - 2 * ε_R := by linarith only [CapCert.eps_small]
  have hrad_sq : (1 - 2 * ε_R) ^ 2 ≤ dot2 B z ^ 2 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hzrad)
      (show 0 ≤ dot2 B z + (1 - 2 * ε_R) by linarith only [hzrad, hnonneg])]
  have htansq : dot2 (Jvec B) z ^ 2 ≤ 4 * ε_R := by
    nlinarith only [hzsq, hrad_sq, sq_nonneg ε_R]
  have hsqrt : (2 * Real.sqrt ε_R) ^ 2 = 4 * ε_R := by
    rw [mul_pow, Real.sq_sqrt CapCert.eps_pos.le]
    norm_num
  have htan : dot2 (Jvec B) z ≤ 2 * Real.sqrt ε_R := by
    by_contra! hl
    have hsum : 0 < dot2 (Jvec B) z + 2 * Real.sqrt ε_R := by
      nlinarith only [hl, Real.sqrt_nonneg ε_R]
    nlinarith only [mul_pos (sub_pos.mpr hl) hsum, htansq, hsqrt]
  have hy_tan : 2 * Real.sqrt ε_R < dot2 (Jvec B) y := by
    change 2 * Real.sqrt ε_R < dot2 (Jvec (-e0_R)) (Wcap (capZ w.t))
    rw [capJB_reflect_e]
    have h0 := CapCert.b_tan_start
    have h1 := CapCert.b_tan_end
    let c := min (-dot2 (Jvec e0_R) Ue_R) (-dot2 (Jvec e0_R) (capZ capBc))
    have hmin : 2 * Real.sqrt ε_R < c := lt_min h0 h1
    refine hmin.trans_le ?_
    rw [← dot2_neg_left]
    apply capZ_dot_lower w.ht <;> rw [dot2_neg_left]
    · exact min_le_left _ _
    · exact min_le_right _ _
  simp only [z, dot2_sub_right, dot2_Jvec_self] at htan
  linarith only [htan, hy_tan]

lemma cap_halfturn_projection_eq (h : ℝ) (z : Plane) :
    dot2 v_R (-rotIso (Real.pi / 6 + h) z) =
      dot2 e0_R z * Real.cos h - dot2 (Jvec e0_R) z * Real.sin h := by
  rw [v_R_eq_unitVec, dot2_neg_right, dot2_unitVec_rotIso,
    show Real.pi / 3 - (Real.pi / 6 + h) = Real.pi / 6 - h by ring]
  simp only [dot2, unitVec_re, unitVec_im, Real.cos_sub, Real.sin_sub, Real.cos_pi_div_six,
    Real.sin_pi_div_six, e0_R, r3h, Jvec_re, Jvec_im]
  ring

lemma DoubleLower.halfturn_chord_projection {O : Set Plane} (h : DoubleLower O) (hO : IsOrbiform O)
    {x : Plane} (hx : x ∈ O) {u a : ℝ} (hu : 0 ≤ u)
    (hxu : x = Ue_R + u • (Te_R - Ue_R)) (ha : a ∈ Set.Icc 0 γ_R) :
    1 / 2 - ε_R ≤ dot2 v_R (-rotIso (Real.pi / 6 + a) x) := by
  rw [cap_halfturn_projection_eq]
  exact h.chord_projection hO hx hu hxu ha

lemma CapPair.return_support_bounds {O : Set Plane} (w : CapPair O) (hO : IsOrbiform O)
    (hLower : LowerExit O) {h : ℝ} (hh : h ∈ Set.Icc 0 γ_R) :
    (17 / 10000 : ℝ) < hAng O (Real.pi / 3 + (Real.pi / 6 + h)) - 1 / 2 ∧
    -ε_R ≤ hAng O (Real.pi / 6 + h) - 1 / 2 ∧
    hAng O ((Real.pi / 6 + h) + 2 * Real.pi / 3) - 1 / 2 < (7 / 1000 : ℝ) ∧
    hAng O (Real.pi / 6 + h) - 1 / 2 < (12 / 1000 : ℝ) := by
  unfold hAng
  rw [show Real.pi / 3 + (Real.pi / 6 + h) = h + Real.pi / 2 by ring,
    show Real.pi / 6 + h = h + Real.pi / 6 by ring,
    show h + Real.pi / 6 + 2 * Real.pi / 3 = h + 5 * Real.pi / 6 by ring,
    ← capA_unitVec, ← capB_unitVec, ← capFdir_unitVec]
  exact w.support_bounds hO hLower hh

end C13b.ZG





