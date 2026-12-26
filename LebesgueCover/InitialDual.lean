/- Adapted from G. Du's C_13b upper-bound formalization (Apache-2.0).
   Modified for the three-orientation rational 499-gon. See NOTICE. -/
module

public import LebesgueCover.Geom
public import LebesgueCover.FrameContacts

@[expose] public section

open Set Real Complex

namespace C13b.ZG

set_option maxHeartbeats 1300000
set_option maxRecDepth 6000


def DoubleUpper (M : Set Plane) : Prop :=
  (∃ d b c, HexContacts M d b c ∧ a_R < d ∧ a_R < c) ∧
  (∃ x ∈ M, x ∈ segment ℝ R_R U_R) ∧
  (∃ y ∈ reflIso (Real.pi / 3) '' M, y ∈ segment ℝ R_R U_R)

private lemma single_point_dual {M : Set Plane} (hM : IsOrbiform M) (hsub : M ⊆ regHex)
    {y : Plane} (hy : S_R y ∈ M) :
    m0_R + dot2 gz_R (y - U_R) ≤ hexDev M δ_R := by
  obtain ⟨b, c, d, hNb, _, hMd, _, _, _⟩ := exists_support_params hM hsub
  obtain ⟨hlam, hmu, hH0y, hty, _, _⟩ := dual_ineqs
  have hpbj := pbj_pos; have hpck := pck_pos
  have hSNb : ‖y - N_R (-b)‖ ≤ 1 := by
    have h1 : ‖S_R y - N_R b‖ ≤ 1 := norm_sub_le_one hM hy hNb
    have heq : dist (S_R y) (S_R (N_R (-b))) = dist y (N_R (-b)) := (reflIso (Real.pi / 3)).dist_eq y (N_R (-b))
    rw [S_R_N, neg_neg, Complex.dist_eq, Complex.dist_eq] at heq; linarith
  have hSMd : ‖y - L_R d‖ ≤ 1 := by
    have h1 : ‖S_R y - M_R d‖ ≤ 1 := norm_sub_le_one hM hy hMd
    have heq : dist (S_R y) (S_R (L_R d)) = dist y (L_R d) := (reflIso (Real.pi / 3)).dist_eq y (L_R d)
    rw [S_R_L, Complex.dist_eq, Complex.dist_eq] at heq; linarith
  have hb_lb : (-b0_R) + dot2 gb_R (y - U_R) ≤ -b := by
    have h1 : dot2 pb_R (y - N_R (-b)) ≤ 1 := (dot2_le_norm_of_unit norm_pb _).trans hSNb
    have hpb1 : dot2 pb_R pb_R = 1 := by rw [dot2_self, norm_pb, one_pow]
    have hsp : y - N_R (-b) = pb_R + (y - U_R) + ((-b0_R) + b) • j_R := by simp only [pb_R, Nm0_R, N_R]; module
    rw [hsp, dot2_add_right, dot2_add_right, dot2_smul_right, hpb1] at h1
    have hgb : dot2 gb_R (y - U_R) = dot2 pb_R (y - U_R) / dot2 pb_R j_R := by rw [gb_R, dot2_smul_left]; ring
    rw [hgb]; have h2 : dot2 pb_R (y - U_R) / dot2 pb_R j_R ≤ -b - (-b0_R) := (div_le_iff₀ hpbj).mpr (by linarith)
    linarith
  have hd_lb : d0_R + dot2 gc_R (y - U_R) ≤ d := by
    have h1 : dot2 pc_R (y - L_R d) ≤ 1 := (dot2_le_norm_of_unit norm_pc _).trans hSMd
    have hpc1 : dot2 pc_R pc_R = 1 := by rw [dot2_self, norm_pc, one_pow]
    have hsp : y - L_R d = pc_R + (y - U_R) + (d0_R - d) • k_R := by simp only [pc_R, G0_R, L_R]; module
    rw [hsp, dot2_add_right, dot2_add_right, dot2_smul_right, hpc1] at h1
    have hgc : dot2 gc_R (y - U_R) = dot2 pc_R (y - U_R) / dot2 pc_R k_R := by rw [gc_R, dot2_smul_left]; ring
    rw [hgc]; have h2 : dot2 pc_R (y - U_R) / dot2 pc_R k_R ≤ d - d0_R := (div_le_iff₀ hpck).mpr (by linarith)
    linarith
  have hh0 : dot2 n0_R (S_R y) ≤ hAng M δ_R := by
    rw [hAng, ← n0_R_eq]; exact hM.dot2_le_supportFn n0_R hy
  have hh1 : hAng M (δ_R + Real.pi / 3) ≤ 1 + dot2 n1_R (N_R b) := by
    rw [hAng, ← n1_R_eq]
    have hcw := hM.constant_width (u := n1_R) (by rw [n1_R_eq]; exact norm_unitVec _)
    have hle := hM.dot2_le_supportFn (-n1_R) hNb
    rw [dot2_neg_left] at hle; linarith
  have hh2_neg : supportFn M (-n2_R) ≤ lam_R * (1 / 2) + mu_R * (1 + dot2 H0_R (M_R d)) := by
    rw [hM.supportFn_le_iff]; intro z hz
    rw [neg_n2_eq den_pos.ne', dot2_add_left, dot2_smul_left, dot2_smul_left]
    have hwz : dot2 (-w_R) z ≤ 1 / 2 := by simpa [neg_w_R_eq_unitVec] using (hsub hz).2.2.2.2.2
    have hHz : dot2 H0_R z ≤ 1 + dot2 H0_R (M_R d) := by
      have := dot2_sub_le_one hM norm_H0 hz hMd; rw [dot2_sub_right] at this; linarith
    nlinarith only [hlam, hmu, hwz, hHz]
  have hh2 : 1 - lam_R * (1 / 2) - mu_R * (1 + dot2 H0_R (M_R d)) ≤ hAng M (δ_R + 2 * Real.pi / 3) := by
    rw [hAng, ← n2_R_eq]
    have hcw := hM.constant_width (u := n2_R) (by rw [n2_R_eq]; exact norm_unitVec _)
    linarith only [hcw, hh2_neg]
  have hterm0 : dot2 n0_R (S_R y) = dot2 (S_R U_R) n0_R + dot2 (S_R n0_R) (y - U_R) := by
    rw [dot2_comm (S_R U_R) n0_R, dot2_sub_right, dot2_S_R_left, dot2_S_R_left]; ring
  have hterm1 : -dot2 n1_R (N_R b) = -dot2 N0_R n1_R + turn_R.im * (-b - (-b0_R)) := by
    have hsp : N_R b - N0_R = (b + (-b0_R)) • j_R := by simp only [N_R, N0_R]; module
    have h := congrArg (dot2 n1_R) hsp
    rw [dot2_sub_right, dot2_smul_right, dot2_n1_j, dot2_comm n1_R N0_R] at h; linarith
  have hterm2 : -mu_R * dot2 H0_R (M_R d) = -mu_R * dot2 H0_R Md0_R + (-(mu_R * H0_R.im)) * (d - d0_R) := by
    have h : dot2 H0_R (M_R d) - dot2 H0_R Md0_R = H0_R.im * (d - d0_R) := by
      simp only [dot2, M_R, Md0_R]; ring
    linear_combination -mu_R * h
  have hgz : dot2 gz_R (y - U_R) =
      dot2 (S_R n0_R) (y - U_R) + turn_R.im * dot2 gb_R (y - U_R) -
        (mu_R * H0_R.im) * dot2 gc_R (y - U_R) := by
    simp only [gz_R, dot2_add_left, dot2_sub_left, dot2_smul_left]; ring
  have hb' : turn_R.im * ((-b0_R) + dot2 gb_R (y - U_R)) ≤ turn_R.im * (-b) :=
    mul_le_mul_of_nonneg_left hb_lb hty.le
  have hmuH : 0 < -(mu_R * H0_R.im) := by nlinarith only [hmu, hH0y]
  have hd' : (-(mu_R * H0_R.im)) * (d0_R + dot2 gc_R (y - U_R)) ≤ (-(mu_R * H0_R.im)) * d :=
    mul_le_mul_of_nonneg_left hd_lb hmuH.le
  have hb'' : turn_R.im * (-b - (-b0_R)) ≥ turn_R.im * dot2 gb_R (y - U_R) := by linarith only [hb']
  have hd'' : (-(mu_R * H0_R.im)) * (d - d0_R) ≥ (-(mu_R * H0_R.im)) * dot2 gc_R (y - U_R) := by linarith only [hd']
  unfold hexDev m0_R
  linarith only [hh0, hh1, hh2, hterm0, hterm1, hterm2, hgz, hb'', hd'']



lemma positive_dual_segment {y : Plane} (hy : y ∈ segment ℝ R_R U_R) :
    0 < m0_R + dot2 gz_R (y - U_R) := by
  obtain ⟨s,t,hs,ht,hst,rfl⟩ := hy
  obtain ⟨_,_,_,_,h0,h1⟩ := dual_ineqs
  have hv : s • R_R + t • U_R - U_R = s • (R_R - U_R) := by
    rw [show t = 1-s by linarith only [hst], sub_smul, one_smul, smul_sub]
    abel
  rw [hv,dot2_smul_right]
  have his : s ≤ 1 := by linarith only [ht,hst]
  rcases hs.eq_or_lt with rfl | hs'
  · simpa using h0
  · linarith only [mul_pos hs' h1, mul_nonneg (sub_nonneg.mpr his) h0.le]

theorem initial_no_upper {M : Set Plane} (hM : IsOrbiform M) (hsub : M ⊆ regHex)
    (hbal : hexDev M (-δ_R) * hexDev M δ_R ≤ 0) : ¬ DoubleUpper M := by
  rintro ⟨_,⟨x,hx,hxr⟩,⟨y,hy,hyr⟩⟩
  have hS : IsOrbiform (reflIso (Real.pi / 3) '' M) := hM.image_isometry _
  have hSsub : reflIso (Real.pi / 3) '' M ⊆ regHex := by
    rintro _ ⟨v,hv,rfl⟩
    exact reflIso_pi_div_three_regHex (hsub hv)
  have hSy : S_R y ∈ M := by
    obtain ⟨v,hv,rfl⟩ := hy
    change S_R (S_R v) ∈ M
    rwa [S_R_invol]
  have hSx : S_R x ∈ reflIso (Real.pi / 3) '' M := ⟨x,hx,rfl⟩
  have h1 : 0 < hexDev M δ_R :=
    (positive_dual_segment hyr).trans_le (single_point_dual hM hsub hSy)
  have h2 : 0 < hexDev (reflIso (Real.pi / 3) '' M) δ_R :=
    (positive_dual_segment hxr).trans_le (single_point_dual hS hSsub hSx)
  rw [IsOrbiform.hexDev_refl60 hM] at h2
  exact (not_lt_of_ge hbal) (mul_pos h2 h1)

end C13b.ZG
