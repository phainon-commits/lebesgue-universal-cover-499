/- Adapted from G. Du's C_13b upper-bound formalization (Apache-2.0).
   Modified for the three-orientation rational 499-gon. See NOTICE. -/
module

public import LebesgueCover.FiniteSupport
public import LebesgueCover.FrameContacts

@[expose] public section

open Set Real Complex

namespace C13b.ZG

set_option maxHeartbeats 1300000
set_option maxRecDepth 6000


/-- Consequences shared by all the automatically covered edges. -/
structure Trimmed (M : Set Plane) (d b c : ℝ) : Prop where
  orb : IsOrbiform M
  hex : M ⊆ regHex
  ctr : HexContacts M d b c
  cp : ∀ z ∈ M, dot2 p_R z ≤ 1 / 2
  ep : ∀ z ∈ M, dot2 (-q_R) z ≤ 1 / 2
  leB : b ≤ a_R
  leC : c ≤ Da_R
  arcZ : ArcBound M ZIv (ZERO_IV, ivNeg ONE_IV)
  arcZb : ArcBound M ZbIv (v2J qIv)
  arcMa : ArcBound M MaIv (v2Neg (v2J pIv))
  uz : ∀ z ∈ M, dot2 nUZ_R z ≤ dUZ_R
  tz : ∀ z ∈ M, dot2 nTZ_R z ≤ dTZ_R

lemma trimmed_of_cuts {M : Set Plane} (hM : IsOrbiform M) (hsub : M ⊆ regHex)
    {d b c : ℝ} (hC : HexContacts M d b c)
    (hCp : hAng M (-Real.pi / 6 + σ_R) ≤ 1 / 2)
    (hEp : hAng M (-5 * Real.pi / 6 + σ_R) ≤ 1 / 2) :
    Trimmed M d b c := by
  have hNb := hC.negV
  have hLc := hC.negW
  have hMdu := hC.posU
  obtain ⟨hpy, hnqj, hvJq, huJp, hnUZy, hnTZJq, hnGMJp, hnGMk, hnINj, hnVGk⟩ := sprague_ineqs
  have hCp' : ∀ z ∈ M, dot2 p_R z ≤ 1 / 2 := fun z hz => by
    rw [p_R_eq_Cp]; exact (hM.dot2_le_supportFn _ hz).trans hCp
  have hEp' : ∀ z ∈ M, dot2 (-q_R) z ≤ 1 / 2 := fun z hz => by
    rw [neg_q_R_eq_Ep]; exact (hM.dot2_le_supportFn _ hz).trans hEp
  have hd_ge : -a_R ≤ d := by
    have h1 := hCp' (M_R d + u_R) hMdu
    have h2 : dot2 p_R (M_R d + u_R) - dot2 p_R Z_R = (d + a_R) * p_R.im := by
      simp only [dot2, M_R, u_R, Z_R, Complex.add_re, Complex.add_im]; ring
    rw [dot2_p_Z] at h2; nlinarith only [h1, h2, hpy]
  have hb_le : b ≤ a_R := by
    have h1 := hEp' (N_R b) hNb
    have hsp : N_R b - Na_R = (b - a_R) • j_R := by simp only [N_R, Na_R]; module
    have h2 : dot2 (-q_R) (N_R b) - dot2 (-q_R) Na_R = (b - a_R) * dot2 (-q_R) j_R := by
      rw [← dot2_sub_right, hsp, dot2_smul_right]
    rw [dot2_neg_q_Na] at h2; nlinarith only [h1, h2, hnqj]
  have hBp_ge : 1 / 2 ≤ supportFn M q_R := by
    have hcw := hM.constant_width norm_q_R
    have : supportFn M (-q_R) ≤ 1 / 2 := (hM.supportFn_le_iff _ _).mpr hEp'
    linarith
  obtain ⟨yB, hyB, hyBq⟩ := exists_on_half_line hM hsub hBp_ge
  set tB := dot2 (Jvec q_R) (yB - Zb_R)
  have hyB_eq : yB - Zb_R = tB • Jvec q_R := by
    have hd := ortho_decomp norm_q_R (yB - Zb_R)
    rw [dot2_sub_right, hyBq, dot2_q_Zb, sub_self, zero_smul, zero_add] at hd; exact hd
  have htB : tB ≤ 0 := by
    have hv : dot2 v_R yB ≤ 1 / 2 := by simpa [v_R_eq_unitVec] using (hsub hyB).2.1
    have h := congrArg (dot2 v_R) hyB_eq
    rw [dot2_sub_right, dot2_v_Zb, dot2_smul_right] at h; nlinarith only [hv, h, hvJq]
  have hFp_ge : 1 / 2 ≤ supportFn M (-p_R) := by
    have hcw := hM.constant_width norm_p_R
    have : supportFn M p_R ≤ 1 / 2 := (hM.supportFn_le_iff _ _).mpr hCp'
    linarith
  obtain ⟨yF, hyF, hyFp⟩ := exists_on_half_line hM hsub hFp_ge
  set tF := dot2 (Jvec p_R) (yF - Ma_R)
  have hyF_eq : yF - Ma_R = tF • Jvec p_R := by
    have hd := ortho_decomp norm_p_R (yF - Ma_R)
    rw [dot2_neg_left] at hyFp
    have hpMa : dot2 p_R Ma_R = -(1 / 2) := by
      rw [← neg_neg (dot2 p_R Ma_R), ← dot2_neg_left, dot2_neg_p_Ma]
    rw [dot2_sub_right, show dot2 p_R yF = -(1 / 2) by linarith, hpMa, sub_self, zero_smul, zero_add] at hd
    exact hd
  have htF : 0 ≤ tF := by
    have hu : dot2 (-u_R) yF ≤ 1 / 2 := by simpa [neg_u_R_eq_unitVec] using (hsub hyF).2.2.2.1
    have h := congrArg (dot2 u_R) hyF_eq
    rw [dot2_sub_right, dot2_u_Ma, dot2_smul_right] at h
    rw [dot2_neg_left] at hu; nlinarith only [hu, h, huJp]
  have hc_le : c ≤ Da_R := by
    have h1 := dot2_sub_le_one hM norm_nGM hLc hyF
    have h2 : dot2 nGM_R (yF - Ma_R) ≤ 0 := by rw [hyF_eq, dot2_smul_right]; nlinarith only [htF, hnGMJp]
    have h3 : dot2 nGM_R nGM_R = 1 := by rw [dot2_self, norm_nGM, one_pow]
    have h4 : L_R c - G_R = (c - Da_R) • k_R := by simp only [L_R, G_R]; module
    have h5 : dot2 nGM_R (L_R c - G_R) ≤ 0 := by
      have hsp : L_R c - G_R = (L_R c - yF) + (yF - Ma_R) - nGM_R := by simp only [nGM_R]; ring
      rw [hsp, dot2_sub_right, dot2_add_right]; linarith only [h1, h2, h3]
    rw [h4, dot2_smul_right] at h5; nlinarith only [h5, hnGMk]

  have hZ : ArcBound M ZIv (ZERO_IV, ivNeg ONE_IV) := by
    refine arc_from_shift (t := (⟨0, -1⟩ : Plane)) Z_in ⟨inIv_zero,inIv_neg inIv_one⟩
      hMdu (r := -(d + a_R)) ?_ (by linarith only [hd_ge])
    apply Complex.ext <;> simp [M_R, u_R, Z_R]
    ring
  have hZb : ArcBound M ZbIv (v2J qIv) :=
    arc_from_shift Zb_in (inVec2_J q_in) hyB hyB_eq htB
  have hMa : ArcBound M MaIv (v2Neg (v2J pIv)) := by
    refine arc_from_shift Ma_in (inVec2_neg (inVec2_J p_in)) hyF (r := -tF)
      ?_ (neg_nonpos.mpr htF)
    rw [hyF_eq, neg_smul, smul_neg, neg_neg]
  refine ⟨hM,hsub,hC,hCp',hEp',hb_le,hc_le,hZ,hZb,hMa,?_,?_⟩
  · intro z hz
    have hz1 := dot2_sub_le_one hM norm_nUZ hz hMdu
    have hz2 : dot2 nUZ_R (M_R d + u_R) - dot2 nUZ_R Z_R =
        (d + a_R) * nUZ_R.im := by
      simp only [dot2, M_R, u_R, Z_R, Complex.add_re, Complex.add_im]
      ring
    rw [dot2_sub_right] at hz1
    unfold dUZ_R
    linarith only [hz1, hz2, mul_nonpos_of_nonneg_of_nonpos
      (show 0 ≤ d+a_R by linarith only [hd_ge]) hnUZy.le]
  · intro z hz
    have hz1 := dot2_sub_le_one hM norm_nTZ hz hyB
    have hz2 := congrArg (dot2 nTZ_R) hyB_eq
    rw [dot2_sub_right] at hz1
    rw [dot2_sub_right, dot2_smul_right] at hz2
    unfold dTZ_R
    linarith only [hz1, hz2, mul_nonpos_of_nonpos_of_nonneg htB hnTZJq.le]

def outerPiece : Nat → ExactPlane → Bool
  | 0, p => testArc p ZIv (ZERO_IV, ivNeg ONE_IV)
  | 1, p => testCone p (nUZIv, dUZIv) (nLLIv, dLLIv)
  | 2, p => testArc p ZbIv (v2J qIv)
  | 3, p => testCone p (v2Neg qIv, HALF_IV) (v2Neg vIv, HALF_IV)
  | 4, p => testCone p (v2Neg vIv, HALF_IV) (v2Neg wIv, HALF_IV)
  | 5, p => testArc p MaIv (v2Neg (v2J pIv))
  | 6, p => testCone p (pIv, HALF_IV) (uIv, HALF_IV)
  | 7, p => testCone p (uIv, HALF_IV) (vIv, HALF_IV)
  | 8, p => testArc p NaIv jIv
  | 9, p => testArc p GIv kIv
  | 10, p => testCone p (wIv, HALF_IV) (v2Neg uIv, HALF_IV)
  | _, _ => false

lemma Trimmed.outer {M : Set Plane} {d b c : ℝ} (h : Trimmed M d b c)
    (hL : ¬ LeavesLL M) (k : Nat) {p : ExactPlane} (hp : outerPiece k p = true) :
    M ⊆ exactPlaneSet p := by
  match k with
  | 0 => exact h.arcZ.mem h.orb hp
  | 1 =>
    have h1 : Guarded M (nUZIv,dUZIv) := ⟨nUZ_R, dUZ_R, nUZ_in, dUZ_in, h.uz⟩
    have h2 : Guarded M (nLLIv,dLLIv) :=
      ⟨nLL_R,dLL_R,nLL_in,dLL_in,fun z hz => le_of_not_gt fun hgt => hL ⟨z,hz,hgt⟩⟩
    exact h1.cone h2 hp
  | 2 => exact h.arcZb.mem h.orb hp
  | 3 => exact (half_guard (inVec2_neg q_in) h.ep).cone (hex_nv_guard h.hex) hp
  | 4 => exact (hex_nv_guard h.hex).cone (hex_nw_guard h.hex) hp
  | 5 => exact h.arcMa.mem h.orb hp
  | 6 => exact (half_guard p_in h.cp).cone (hex_u_guard h.hex) hp
  | 7 => exact (hex_u_guard h.hex).cone (hex_v_guard h.hex) hp
  | 8 => exact (n_arc h.ctr.negV h.leB a_in).mem h.orb hp
  | 9 => exact (l_arc h.ctr.negW h.leC Da_in).mem h.orb hp
  | 10 => exact (hex_w_guard h.hex).cone (hex_nu_guard h.hex) hp
  | _ + 11 => simp [outerPiece] at hp

end C13b.ZG
