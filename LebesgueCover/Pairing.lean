module

public import LebesgueCover.Chord
public import LebesgueCover.EdgeCover
public import LebesgueCover.InitialDual

@[expose] public section

open Set Real Complex

namespace C13b.ZG

set_option maxHeartbeats 1300000
set_option maxRecDepth 6000


lemma c0_lt_d0 : c0_R < d0_R :=
  sub_pos.mp (pos_of_inIv (inIv_sub d0_in c0_in) (by decide +kernel))

lemma b0_pos : 0 < b0_R := by norm_num [b0_R]

lemma b0_lt_turn : b0_R < -bV_R := by norm_num [b0_R,bV_R]

lemma Trimmed.other_cap {M : Set Plane} {d b c : ℝ} (h : Trimmed M d b c)
    (hc : c0_R ≤ c) : d ≤ d0_R := by
  have hh := dot2_sub_le_one h.orb norm_H0 h.ctr.negW h.ctr.negU
  have hk : 0 < dot2 H0_R k_R := pos_of_inIv (inIv_v2Dot H0_in k_in) (by decide +kernel)
  have hi := dual_ineqs.2.2.1
  have hL : L_R c - Q0_R = (c-c0_R) • k_R := by
    simp only [Q0_R, L_R]
    module
  have hD : dot2 H0_R (Md0_R - M_R d) = H0_R.im * (d0_R - d) := by
    simp only [dot2,Md0_R,M_R,Complex.sub_re,Complex.sub_im]
    ring
  have hv : L_R c - M_R d = H0_R + (L_R c - Q0_R) + (Md0_R - M_R d) := by
    rw [H0_R]
    abel
  rw [hv, dot2_add_right, dot2_add_right, hD, dot2_self, norm_H0, one_pow,
      hL, dot2_smul_right] at hh
  by_contra hbad
  have h1 := mul_nonneg (sub_nonneg.mpr hc) hk.le
  have h2 := mul_pos_of_neg_of_neg hi (sub_neg.mpr (lt_of_not_ge hbad))
  linarith only [hh,h1,h2]

lemma disk_proj_N {M : Set Plane} (hM : IsOrbiform M) {b B : ℝ}
    (hm : N_R b ∈ M) (hb : b ≤ B) {x : Plane}
    (hn : ‖x - N_R B‖ = 1) (hp : 0 < dot2 (x - N_R B) j_R)
    {z : Plane} (hz : z ∈ M) : dot2 (x - N_R B) (z-x) ≤ 0 := by
  have hi := dot2_sub_le_one hM hn hz hm
  have ha : N_R b - N_R B = (b-B) • j_R := by simp only [N_R]; module
  have he := congrArg (dot2 (x-N_R B)) ha
  rw [dot2_sub_right, dot2_smul_right] at he
  rw [dot2_sub_right] at hi
  rw [dot2_sub_right, dot2_arc_pt hn]
  linarith only [hi, he, mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hb) hp.le]

lemma disk_proj_L {M : Set Plane} (hM : IsOrbiform M) {c C : ℝ}
    (hm : L_R c ∈ M) (hc : c ≤ C) {x : Plane}
    (hn : ‖x - L_R C‖ = 1) (hp : 0 < dot2 (x - L_R C) k_R)
    {z : Plane} (hz : z ∈ M) : dot2 (x - L_R C) (z-x) ≤ 0 := by
  have hi := dot2_sub_le_one hM hn hz hm
  have ha : L_R c - L_R C = (c-C) • k_R := by simp only [L_R]; module
  have he := congrArg (dot2 (x-L_R C)) ha
  rw [dot2_sub_right,dot2_smul_right] at he
  rw [dot2_sub_right] at hi
  rw [dot2_sub_right, dot2_arc_pt hn]
  linarith only [hi, he, mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hc) hp.le]

lemma dRU_eq : dot2 nRU_R U_R = dRU_R := by
  simp only [nRU_R,dRU_R,Jvec,dot2,Complex.sub_re,Complex.sub_im,Complex.neg_re,Complex.neg_im]
  ring

lemma Rj_pos : 0 < dot2 (R_R-N0_R) j_R :=
  pos_of_inIv (inIv_v2Dot (inVec2_sub R_in N0_in) j_in) (by decide +kernel)

lemma Rk_pos : 0 < dot2 (R_R-Q0_R) k_R :=
  pos_of_inIv (inIv_v2Dot (inVec2_sub R_in Q0_in) k_in) (by decide +kernel)

lemma Trimmed.R_block {M : Set Plane} {d b c : ℝ} (h : Trimmed M d b c)
    (hb : b ≤ b0_R) (hc : c ≤ c0_R) : ¬ LeavesRU M := by
  rintro ⟨z,hz,hz'⟩
  have h1 : dot2 (R_R-N0_R) (z-R_R) ≤ 0 :=
    disk_proj_N h.orb h.ctr.negV hb norm_RR.1 Rj_pos hz
  have h2 : dot2 (R_R-Q0_R) (z-R_R) ≤ 0 :=
    disk_proj_L h.orb h.ctr.negW hc norm_RR.2 Rk_pos hz
  have hN := inVec2_sub R_in N0_in
  have hL := inVec2_sub R_in Q0_in
  have h3 := cone_dot_nonpos
    (pos_of_inIv (inIv_v2Cross hN hL) (by decide +kernel))
    (nonneg_of_inIv (inIv_v2Cross hN nRU_in) (by decide +kernel))
    (nonneg_of_inIv (inIv_v2Cross nRU_in hL) (by decide +kernel)) h1 h2
  rw [dot2_sub_right] at h3
  exact (not_lt_of_ge (sub_nonpos.mp h3)) hz'

lemma Trimmed.U_block {M : Set Plane} {d b c : ℝ} (h : Trimmed M d b c)
    (hb : b ≤ -b0_R) (hc : c ≤ d0_R) : ¬ LeavesRU M := by
  rintro ⟨z,hz,hz'⟩
  have h1 : dot2 pb_R (z-U_R) ≤ 0 :=
    disk_proj_N h.orb h.ctr.negV hb norm_pb pbj_pos hz
  have h2 : dot2 pc_R (z-U_R) ≤ 0 :=
    disk_proj_L h.orb h.ctr.negW hc norm_pc pck_pos hz
  have h3 := cone_dot_nonpos
    (pos_of_inIv (inIv_v2Cross pb_in pc_in) (by decide +kernel))
    (nonneg_of_inIv (inIv_v2Cross pb_in nRU_in) (by decide +kernel))
    (nonneg_of_inIv (inIv_v2Cross nRU_in pc_in) (by decide +kernel)) h1 h2
  rw [dot2_sub_right,dRU_eq] at h3
  exact (not_lt_of_ge (sub_nonpos.mp h3)) hz'


lemma Trimmed.RU_segment {M : Set Plane} {d b c : ℝ} (h : Trimmed M d b c)
    (hb : b ≤ b0_R) (hc : c ≤ d0_R) (ht : LeavesTop M) :
    ∃ z ∈ M, z ∈ segment ℝ R_R U_R := by
  obtain ⟨z,hz,hz'⟩ := (ht.props h).2.2.2.1 (hb.trans b0_lt_turn.le) hc
  have hl : dot2 (R_R-N0_R) (U_R-R_R) < 0 :=
    neg_of_inIv (inIv_v2Dot (inVec2_sub R_in N0_in) (inVec2_sub U_in R_in)) (by decide +kernel)
  have hr : 0 < dot2 pc_R (U_R-R_R) :=
    pos_of_inIv (inIv_v2Dot pc_in (inVec2_sub U_in R_in)) (by decide +kernel)
  have h1 : ∀ x ∈ M, dot2 (R_R-N0_R) x ≤ dot2 (R_R-N0_R) R_R := by
    intro x hx
    rw [← sub_nonpos, ← dot2_sub_right]
    exact disk_proj_N h.orb h.ctr.negV hb norm_RR.1 Rj_pos hx
  have h2 : ∀ x ∈ M, dot2 pc_R x ≤ dot2 pc_R U_R := by
    intro x hx
    rw [← sub_nonpos, ← dot2_sub_right]
    exact disk_proj_L h.orb h.ctr.negW hc norm_pc pck_pos hx
  obtain ⟨y,hy,⟨s,hs,hys⟩,_⟩ :=
    radial_chord h.orb h.hex (n:=nRU_R) rfl (pos_of_inIv dRU_in (by decide +kernel)) hl hr h1 h2 hz hz'
  refine ⟨y,hy,1-s,s,sub_nonneg.mpr hs.2,hs.1,by ring,?_⟩
  rw [hys,sub_smul,one_smul,smul_sub]
  abel

lemma no_right_exit {M T : Set Plane} {d b c : ℝ}
    (h : Trimmed M d b c) (ht : LeavesTop M)
    (h' : Trimmed T c (-b) d) (ht' : LeavesTop T)
    (hr : reflIso (Real.pi / 3) '' T = M) : b < b0_R := by
  by_contra hh
  have hb : -b ≤ -b0_R := neg_le_neg (le_of_not_gt hh)
  obtain ⟨_,_,hV,hmid,hjoint⟩ := ht'.props h'
  rcases le_total c0_R c with hc|hc
  · have hd := h.other_cap hc
    have hbu : -b ≤ -bV_R := by linarith only [hb,b0_pos,b0_lt_turn]
    exact h'.U_block hb hd (hmid hbu hd)
  · have hleft := (ht.props h).2.2.2.1 (by linarith only [hV]) (hc.trans c0_lt_d0.le)
    apply hjoint hb
    rwa [hr]

lemma above_c0 {M : Set Plane} {d b c : ℝ} (h : Trimmed M d b c) (ht : LeavesTop M)
    (hb : b ≤ b0_R) : c0_R < c := by
  by_contra hh
  have hc := le_of_not_gt hh
  exact h.R_block hb hc ((ht.props h).2.2.2.1 (hb.trans b0_lt_turn.le) (hc.trans c0_lt_d0.le))

lemma upper_pair {M : Set Plane} (hM : IsOrbiform M) (hsub : M ⊆ regHex)
    (hCp : hAng M (-Real.pi / 6 + σ_R) ≤ 1 / 2)
    (hEp : hAng M (-5 * Real.pi / 6 + σ_R) ≤ 1 / 2) (ht : LeavesTop M)
    (hSCp : hAng (reflIso (Real.pi/3) '' M) (-Real.pi / 6 + σ_R) ≤ 1 / 2)
    (hSEp : hAng (reflIso (Real.pi/3) '' M) (-5 * Real.pi / 6 + σ_R) ≤ 1 / 2)
    (ht' : LeavesTop (reflIso (Real.pi/3) '' M)) : DoubleUpper M := by
  let T := reflIso (Real.pi/3) '' M
  have hT : IsOrbiform T := hM.image_isometry _
  have hsT : T ⊆ regHex := by
    rintro _ ⟨v,hv,rfl⟩
    exact reflIso_pi_div_three_regHex (hsub hv)
  have hr : reflIso (Real.pi / 3) '' T = M := by
    ext z
    constructor
    · rintro ⟨y,⟨v,hv,rfl⟩,rfl⟩
      change S_R (S_R v) ∈ M
      rwa [S_R_invol]
    · intro hz
      exact ⟨S_R z,⟨z,hz,rfl⟩,S_R_invol z⟩
  obtain ⟨d,b,c,hC⟩ := HexContacts.exist hM hsub
  have hC' : HexContacts T c (-b) d := HexContacts.of_negative hT hsT
    ⟨_,hC.negW,S_R_L c⟩ ⟨_,hC.negV,S_R_N b⟩ ⟨_,hC.negU,S_R_M d⟩
  have h := trimmed_of_cuts hM hsub hC hCp hEp
  have h' := trimmed_of_cuts hT hsT hC' hSCp hSEp
  have hb := no_right_exit h ht h' ht' hr
  have hb' := no_right_exit h' ht' (show Trimmed M d (- -b) c by simpa only [neg_neg] using h) ht rfl
  have hd := h.other_cap (above_c0 h ht hb.le).le
  have hc := h'.other_cap (above_c0 h' ht' hb'.le).le
  exact ⟨⟨d,b,c,hC,(ht'.props h').1,(ht.props h).1⟩,
    h.RU_segment hb.le hc ht,h'.RU_segment hb'.le hd ht'⟩

end C13b.ZG
