module

public import LebesgueCover.CapDefs

@[expose] public section

open Real Complex

namespace C13b.ZG.CapCert

set_option maxRecDepth 5000
set_option maxHeartbeats 8000000

abbrev epsI : Iv := εIv
lemma eps_in : inIv ε_R epsI := ε_in

def ζI : Iv := ivSub (v2Dot e0Iv TeIv) HALF_IV
lemma ζ_in : inIv capζ ζI := inIv_sub (inIv_v2Dot e0_in Te_in) inIv_half

lemma eps_pos : 0 < ε_R := pos_of_inIv eps_in (by decide +kernel)
lemma eps_small : 0 < 1 / 2 - ε_R := pos_of_inIv (inIv_sub inIv_half eps_in) (by decide +kernel)
lemma ζ_gt : ε_R < capζ :=
  sub_pos.mp (pos_of_inIv (inIv_sub ζ_in eps_in) (by decide +kernel))

def ρI : Iv := ivDiv (ivMul TWO_IV epsI) (ivAdd epsI ζI)
lemma ρ_in : inIv capρ ρI :=
  inIv_div (inIv_mul inIv_two eps_in) (inIv_add eps_in ζ_in) (Or.inl (by decide +kernel))
lemma ρ_pos : 0 < capρ := pos_of_inIv ρ_in (by decide +kernel)

lemma ρ_upper : capρ < (12478 / 100000 : ℝ) := by
  have hr : inIv (12478 / 100000 : ℝ) (ivRat 12478 100000) := by
    simpa using inIv_rat 12478 (by decide : 0 < 100000)
  exact sub_pos.mp (pos_of_inIv (inIv_sub hr ρ_in) (by decide +kernel))

def ΔI : Vec2Iv := v2Scale ρI (v2Sub TeIv UeIv)
lemma Δ_in : inVec2 capΔ ΔI := inVec2_scale ρ_in (inVec2_sub Te_in Ue_in)

def κI : Iv := ivDiv (ivSq (v2Dot (v2J e0Iv) ΔI)) (ivMul (ivRat 4 1) epsI)
lemma κ_in : inIv capκ κI := by
  have h4 : inIv 4 (ivRat 4 1) := by simpa using inIv_rat 4 (by decide : 0 < 1)
  exact inIv_div (inIv_sq (inIv_v2Dot (inVec2_J e0_in) Δ_in))
    (inIv_mul h4 eps_in) (Or.inl (by decide +kernel))
lemma κ_pos : 0 < capκ := pos_of_inIv κ_in (by decide +kernel)
lemma κ_small : capκ < 1 / 2 :=
  sub_pos.mp (pos_of_inIv (inIv_sub inIv_half κ_in) (by decide +kernel))

def capDenI : Iv := ivAdd ONE_IV (ivMul TWO_IV κI)
def BcI : Iv := ivDiv (ivAdd ONE_IV κI) capDenI
def dcI : Iv := ivDiv (ivSub ONE_IV (ivMul TWO_IV κI)) capDenI
lemma Bc_in : inIv capBc BcI :=
  inIv_div (inIv_add inIv_one κ_in) (inIv_add inIv_one (inIv_mul inIv_two κ_in))
    (Or.inl (by decide +kernel))
lemma dc_in : inIv capdc dcI :=
  inIv_div (inIv_sub inIv_one (inIv_mul inIv_two κ_in))
    (inIv_add inIv_one (inIv_mul inIv_two κ_in)) (Or.inl (by decide +kernel))
lemma Bc_pos : 0 < capBc := pos_of_inIv Bc_in (by decide +kernel)
lemma dc_pos : 0 < capdc := pos_of_inIv dc_in (by decide +kernel)

lemma Bc_upper : capBc < (99891 / 100000 : ℝ) := by
  have hr : inIv (99891 / 100000 : ℝ) (ivRat 99891 100000) := by
    simpa using inIv_rat 99891 (by decide : 0 < 100000)
  exact sub_pos.mp (pos_of_inIv (inIv_sub hr Bc_in) (by decide +kernel))
lemma dc_lower : (9956 / 10000 : ℝ) < capdc := by
  have hr : inIv (9956 / 10000 : ℝ) (ivRat 9956 10000) := by
    simpa using inIv_rat 9956 (by decide : 0 < 10000)
  exact sub_pos.mp (pos_of_inIv (inIv_sub dc_in hr) (by decide +kernel))

def endI : Vec2Iv := v2Add UeIv (v2Scale BcI ΔI)
lemma end_in : inVec2 (capZ capBc) endI := inVec2_add Ue_in (inVec2_scale Bc_in Δ_in)

def fRadI (z : Vec2Iv) : Iv := ivSub ONE_IV (ivSq (ivSub HALF_IV z.1))
def fRootI (z : Vec2Iv) : Iv := ivSqrt (fRadI z)
def fI (z : Vec2Iv) : Iv := ivAdd z.2 (fRootI z)
def slopeI (z : Vec2Iv) : Iv :=
  ivAdd ΔI.2 (ivDiv (ivMul (ivSub HALF_IV z.1) ΔI.1) (fRootI z))
lemma fRad_in {z : Plane} {iz : Vec2Iv} (hz : inVec2 z iz) :
    inIv (1 - (1 / 2 - z.re) ^ 2) (fRadI iz) :=
  inIv_sub inIv_one (inIv_sq (inIv_sub inIv_half hz.1))
lemma fRoot_in {z : Plane} {iz : Vec2Iv} (hz : inVec2 z iz)
    (hr : 0 ≤ (fRadI iz).1) : inIv (capFRoot z) (fRootI iz) :=
  inIv_sqrt (fRad_in hz) hr
lemma slope_in {z : Plane} {iz : Vec2Iv} (hz : inVec2 z iz) (hr : 0 ≤ (fRadI iz).1)
    (hs : 0 < (fRootI iz).1) : inIv (capSlope z) (slopeI iz) :=
  inIv_add Δ_in.2
    (inIv_div (inIv_mul (inIv_sub inIv_half hz.1) Δ_in.1) (fRoot_in hz hr) (Or.inl hs))
lemma startRad_pos : 0 < 1 - (1 / 2 - Ue_R.re) ^ 2 :=
  pos_of_inIv (fRad_in Ue_in) (by decide +kernel)
lemma endRad_pos : 0 < 1 - (1 / 2 - (capZ capBc).re) ^ 2 :=
  pos_of_inIv (fRad_in end_in) (by decide +kernel)
lemma start_below : Ue_R.im < Z_R.im :=
  sub_pos.mp (pos_of_inIv (inIv_sub Z_in.2 Ue_in.2) (by decide +kernel))
lemma slope0_in : inIv (capSlope Ue_R) (slopeI UeIv) :=
  slope_in Ue_in (by decide +kernel) (by decide +kernel)
lemma slope1_in : inIv (capSlope (capZ capBc)) (slopeI endI) :=
  slope_in end_in (by decide +kernel) (by decide +kernel)
lemma slope1_pos : 0 < capSlope (capZ capBc) := pos_of_inIv slope1_in (by decide +kernel)

def D1I : Iv := fI endI
lemma D1_in : inIv capD1 D1I := inIv_add end_in.2 (fRoot_in end_in (by decide +kernel))
lemma D1_lower : -(12040 / 100000 : ℝ) < capD1 := by
  have hr : inIv (-(12040 / 100000 : ℝ)) (ivRat (-12040) 100000) := by
    simpa [neg_div] using inIv_rat (-12040) (by decide : 0 < 100000)
  exact sub_pos.mp (pos_of_inIv (inIv_sub D1_in hr) (by decide +kernel))
lemma D1_upper : capD1 < -(12039 / 100000 : ℝ) := by
  have hr : inIv (-(12039 / 100000 : ℝ)) (ivRat (-12039) 100000) := by
    simpa [neg_div] using inIv_rat (-12039) (by decide : 0 < 100000)
  exact sub_pos.mp (pos_of_inIv (inIv_sub hr D1_in) (by decide +kernel))
lemma D1_add_a_lt : capD1 + a_R < (5 / 1000 : ℝ) := by
  have hr : inIv (5 / 1000 : ℝ) (ivRat 5 1000) := by
    simpa using inIv_rat 5 (by decide : 0 < 1000)
  exact sub_pos.mp (pos_of_inIv (inIv_sub hr (inIv_add D1_in a_in)) (by decide +kernel))

def gapI : Iv := ivSub HALF_IV (v2Dot AminusIv (NIv D1I))
lemma gap_in : inIv capGap gapI := inIv_sub inIv_half (inIv_v2Dot Aminus_in (N_in D1_in))
lemma gap_pos : 0 < capGap := pos_of_inIv gap_in (by decide +kernel)
def qRadI : Iv := ivSub ONE_IV (ivSq gapI)
lemma qRad_in : inIv (1 - capGap ^ 2) qRadI := inIv_sub inIv_one (inIv_sq gap_in)
lemma qRad_pos : 0 < 1 - capGap ^ 2 := pos_of_inIv qRad_in (by decide +kernel)
def qRootI : Iv := ivSqrt qRadI
lemma qRoot_in : inIv capQRoot qRootI := inIv_sqrt qRad_in (by decide +kernel)
def qmI : Iv := ivSub (v2Dot (v2J AminusIv) (NIv D1I)) qRootI
lemma qm_in : inIv capQm qmI :=
  inIv_sub (inIv_v2Dot (inVec2_J Aminus_in) (N_in D1_in)) qRoot_in
lemma qm_pos : 0 < capQm := pos_of_inIv qm_in (by decide +kernel)
def cI : Iv :=
  ivSub (ivDiv (ivMul gapI (v2Dot AminusIv jIv)) qRootI) (v2Dot (v2J AminusIv) jIv)
lemma c_in : inIv capC cI :=
  inIv_sub (inIv_div (inIv_mul gap_in (inIv_v2Dot Aminus_in j_in)) qRoot_in (Or.inl (by decide +kernel)))
    (inIv_v2Dot (inVec2_J Aminus_in) j_in)
lemma c_pos : 0 < capC := pos_of_inIv c_in (by decide +kernel)

def yI : Vec2Iv := v2Add (v2Scale HALF_IV AminusIv) (v2Scale qmI (v2J AminusIv))
lemma y_in : inVec2 capY yI :=
  inVec2_add (inVec2_scale inIv_half Aminus_in)
    (inVec2_scale qm_in (inVec2_J Aminus_in))

def pI : Vec2Iv := meetIv UeIv (NIv D1I)
def p1I : Vec2Iv := v2Sub pI UeIv
def p2I : Vec2Iv := v2Sub pI (NIv D1I)
def detI : Iv := v2Cross p1I p2I
lemma p_in : inVec2 capP pI := inVec2_meet Ue_in (N_in D1_in) (by decide +kernel) (by decide +kernel)
lemma p1_in : inVec2 capP1 p1I := inVec2_sub p_in Ue_in
lemma p2_in : inVec2 capP2 p2I := inVec2_sub p_in (N_in D1_in)
lemma det_in : inIv capDet detI := inIv_v2Cross p1_in p2_in
lemma det_pos : 0 < capDet := pos_of_inIv det_in (by decide +kernel)
lemma meet_sq_pos : 0 < dot2 (N_R capD1 - Ue_R) (N_R capD1 - Ue_R) :=
  pos_of_inIv (inIv_v2Dot (inVec2_sub (N_in D1_in) Ue_in) (inVec2_sub (N_in D1_in) Ue_in))
    (by decide +kernel)
lemma meet_rad_nonneg : 0 ≤ 1 / dot2 (N_R capD1 - Ue_R) (N_R capD1 - Ue_R) - 1 / 4 :=
  nonneg_of_inIv
    (inIv_sub (inIv_div inIv_one
      (inIv_v2Dot (inVec2_sub (N_in D1_in) Ue_in) (inVec2_sub (N_in D1_in) Ue_in))
      (Or.inl (by decide +kernel))) inIv_quarter)
    (by decide +kernel)
lemma disc_j_neg : dot2 capP2 j_R < 0 :=
  neg_of_inIv (inIv_v2Dot p2_in j_in) (by decide +kernel)
lemma disc_j_lower : -(15 / 1000 : ℝ) < dot2 capP2 j_R := by
  have hr : inIv (15 / 1000 : ℝ) (ivRat 15 1000) := by
    simpa using inIv_rat 15 (by decide : 0 < 1000)
  have hp := pos_of_inIv (inIv_add (inIv_v2Dot p2_in j_in) hr) (by decide +kernel)
  linarith only [hp]
lemma disc_Δ_neg : dot2 capP1 capΔ < 0 :=
  neg_of_inIv (inIv_v2Dot p1_in Δ_in) (by decide +kernel)

def gammaI : Vec2Iv := haIv (ivRat 5371 100000)
lemma gamma_in : inVec2 (unitVec γ_R) gammaI := by
  rw [γ_R, unitVec_two_arctan]
  simpa [gammaI] using inVec2_ha (inIv_rat 5371 (by decide : 0 < 100000)) (by decide +kernel)
def baseBI : Vec2Iv := v2Neg e0Iv
def baseAI : Vec2Iv := (ZERO_IV, ONE_IV)
lemma baseB_in : inVec2 (-e0_R) baseBI := inVec2_neg e0_in
lemma baseA_in : inVec2 (⟨0, 1⟩ : Plane) baseAI := ⟨inIv_zero, inIv_one⟩
def bgI : Vec2Iv := v2MulC gammaI baseBI
def agI : Vec2Iv := v2MulC gammaI baseAI
def fgI : Vec2Iv := v2MulC gammaI fIv
lemma bg_in : inVec2 (capB γ_R) bgI := inVec2_mulC gamma_in baseB_in
lemma ag_in : inVec2 (capA γ_R) agI := inVec2_mulC gamma_in baseA_in
lemma fg_in : inVec2 (capFdir γ_R) fgI := inVec2_mulC gamma_in f_in

lemma lam_in : inIv (capLam γ_R) (ivDiv (v2Cross bgI p2I) detI) :=
  inIv_div (inIv_v2Cross bg_in p2_in) det_in (Or.inl (by decide +kernel))
lemma mu_in : inIv (capMu γ_R) (ivDiv (v2Cross p1I bgI) detI) :=
  inIv_div (inIv_v2Cross p1_in bg_in) det_in (Or.inl (by decide +kernel))
lemma l0_lower : (5 / 1000000000 : ℝ) < capL0 := by
  have hr : inIv (5 / 1000000000 : ℝ) (ivRat 5 1000000000) := by
    simpa using inIv_rat 5 (by decide : 0 < 1000000000)
  exact sub_pos.mp (pos_of_inIv
    (inIv_sub
      (inIv_sub (inIv_add (inIv_sub (inIv_neg (inIv_v2Dot bg_in p_in)) (inIv_v2Dot fg_in Z_in))
        (inIv_v2Dot ag_in y_in)) inIv_half) hr) (by decide +kernel))
lemma l0_pos : 0 < capL0 := (by norm_num : (0 : ℝ) < 5 / 1000000000).trans l0_lower
lemma ca_in : inIv capCA
    (ivAdd (ivMul cI (v2Dot agI (v2J AminusIv)))
      (ivMul (ivDiv (v2Cross p1I bgI) detI) (v2Dot p2I jIv))) :=
  inIv_add (inIv_mul c_in (inIv_v2Dot ag_in (inVec2_J Aminus_in)))
    (inIv_mul mu_in (inIv_v2Dot p2_in j_in))
lemma ca_pos : 0 < capCA := pos_of_inIv ca_in (by decide +kernel)
lemma m0_lower : (51 / 100000 : ℝ) < capM0 := by
  have hr : inIv (51 / 100000 : ℝ) (ivRat 51 100000) := by
    simpa using inIv_rat 51 (by decide : 0 < 100000)
  exact sub_pos.mp (pos_of_inIv
    (inIv_sub
      (inIv_add (inIv_sub (inIv_mul (inIv_neg lam_in) (inIv_v2Dot p1_in Δ_in))
        (inIv_mul fg_in.2 slope0_in)) (inIv_mul (inIv_mul ca_in slope1_in) dc_in)) hr)
    (by decide +kernel))
lemma m0_pos : 0 < capM0 := (by norm_num : (0 : ℝ) < 51 / 100000).trans m0_lower

lemma lam_gamma_pos : 0 < capLam γ_R := pos_of_inIv lam_in (by decide +kernel)
lemma mu_gamma_pos : 0 < capMu γ_R := pos_of_inIv mu_in (by decide +kernel)
lemma f_gamma_im_pos : 0 < (capFdir γ_R).im := pos_of_inIv fg_in.2 (by decide +kernel)
lemma a_gamma_n_pos : 0 < dot2 (capA γ_R) Aminus_R :=
  pos_of_inIv (inIv_v2Dot ag_in Aminus_in) (by decide +kernel)
lemma a_gamma_Jn_pos : 0 < dot2 (capA γ_R) (Jvec Aminus_R) :=
  pos_of_inIv (inIv_v2Dot ag_in (inVec2_J Aminus_in)) (by decide +kernel)
lemma p_im_neg : p_R.im < 0 := neg_of_inIv C13b.ZG.p_in.2 (by decide +kernel)

lemma a_base_n_pos : 0 < dot2 (⟨0, 1⟩ : Plane) Aminus_R :=
  pos_of_inIv (inIv_v2Dot baseA_in Aminus_in) (by decide +kernel)
lemma a_base_Jn_pos : 0 < dot2 (⟨0, 1⟩ : Plane) (Jvec Aminus_R) :=
  pos_of_inIv (inIv_v2Dot baseA_in (inVec2_J Aminus_in)) (by decide +kernel)
lemma lam_base_num_pos : 0 < cross2 (-e0_R) capP2 :=
  pos_of_inIv (inIv_v2Cross baseB_in p2_in) (by decide +kernel)
lemma mu_base_num_pos : 0 < cross2 capP1 (-e0_R) :=
  pos_of_inIv (inIv_v2Cross p1_in baseB_in) (by decide +kernel)
lemma lam_gamma_num_pos : 0 < cross2 (capB γ_R) capP2 :=
  pos_of_inIv (inIv_v2Cross bg_in p2_in) (by decide +kernel)
lemma mu_gamma_num_pos : 0 < cross2 capP1 (capB γ_R) :=
  pos_of_inIv (inIv_v2Cross p1_in bg_in) (by decide +kernel)
lemma mu_gamma_lt : capMu γ_R < (23 / 100 : ℝ) := by
  have hr : inIv (23 / 100 : ℝ) (ivRat 23 100) := by
    simpa using inIv_rat 23 (by decide : 0 < 100)
  exact sub_pos.mp (pos_of_inIv (inIv_sub hr mu_in) (by decide +kernel))
lemma mu_base_tan_pos : 0 < dot2 capP1 (-e0_R) :=
  pos_of_inIv (inIv_v2Dot p1_in baseB_in) (by decide +kernel)
lemma mu_gamma_tan_pos : 0 < dot2 capP1 (capB γ_R) :=
  pos_of_inIv (inIv_v2Dot p1_in bg_in) (by decide +kernel)
lemma b_base_tan_pos : 0 < dot2 (Jvec (-e0_R)) capP :=
  pos_of_inIv (inIv_v2Dot (inVec2_J baseB_in) p_in) (by decide +kernel)
lemma b_gamma_tan_pos : 0 < dot2 (Jvec (capB γ_R)) capP :=
  pos_of_inIv (inIv_v2Dot (inVec2_J bg_in) p_in) (by decide +kernel)

def lowCenterI : Vec2Iv := (HALF_IV, D1I)
lemma lowCenter_in : inVec2 (capUp capD1) lowCenterI := ⟨inIv_half, D1_in⟩
lemma f_base_tan_neg : dot2 (Jvec f_R) (capUp capD1) < 0 :=
  neg_of_inIv (inIv_v2Dot (inVec2_J f_in) lowCenter_in) (by decide +kernel)
lemma f_gamma_tan_neg : dot2 (Jvec (capFdir γ_R)) (capUp capD1) < 0 :=
  neg_of_inIv (inIv_v2Dot (inVec2_J fg_in) lowCenter_in) (by decide +kernel)
lemma f_base_support_lt : 1 / 2 + dot2 f_R (capUp capD1) < (7 / 1000 : ℝ) := by
  have hr : inIv (7 / 1000 : ℝ) (ivRat 7 1000) := by
    simpa using inIv_rat 7 (by decide : 0 < 1000)
  exact sub_pos.mp
    (pos_of_inIv (inIv_sub hr (inIv_add inIv_half (inIv_v2Dot f_in lowCenter_in))) (by decide +kernel))
lemma b_gamma_support_lt : dot2 (capB γ_R) capP < (5118 / 10000 : ℝ) := by
  have hr : inIv (5118 / 10000 : ℝ) (ivRat 5118 10000) := by
    simpa using inIv_rat 5118 (by decide : 0 < 10000)
  exact sub_pos.mp (pos_of_inIv (inIv_sub hr (inIv_v2Dot bg_in p_in)) (by decide +kernel))
lemma a_base_support_gt : (5017 / 10000 : ℝ) < dot2 (⟨0, 1⟩ : Plane) capY := by
  have hr : inIv (5017 / 10000 : ℝ) (ivRat 5017 10000) := by
    simpa using inIv_rat 5017 (by decide : 0 < 10000)
  exact sub_pos.mp (pos_of_inIv (inIv_sub (inIv_v2Dot baseA_in y_in) hr) (by decide +kernel))
lemma a_gamma_support_gt : (5017 / 10000 : ℝ) < dot2 (capA γ_R) capY := by
  have hr : inIv (5017 / 10000 : ℝ) (ivRat 5017 10000) := by
    simpa using inIv_rat 5017 (by decide : 0 < 10000)
  exact sub_pos.mp (pos_of_inIv (inIv_sub (inIv_v2Dot ag_in y_in) hr) (by decide +kernel))

private lemma rotated_gamma_in {z : Plane} {iz : Vec2Iv} (hz : inVec2 z iz) :
    inIv (dot2 e0_R z * Real.cos γ_R - dot2 (Jvec e0_R) z * Real.sin γ_R)
      (ivSub (ivMul (v2Dot e0Iv iz) gammaI.1) (ivMul (v2Dot (v2J e0Iv) iz) gammaI.2)) :=
  inIv_sub (inIv_mul (inIv_v2Dot e0_in hz) gamma_in.1)
    (inIv_mul (inIv_v2Dot (inVec2_J e0_in) hz) gamma_in.2)
lemma rotated_gamma_start_gt : 1 / 2 - ε_R <
    dot2 e0_R Ue_R * Real.cos γ_R - dot2 (Jvec e0_R) Ue_R * Real.sin γ_R :=
  sub_pos.mp (pos_of_inIv (inIv_sub (rotated_gamma_in Ue_in) (inIv_sub inIv_half eps_in)) (by decide +kernel))
lemma rotated_gamma_end_gt : 1 / 2 - ε_R <
    dot2 e0_R (capZ capBc) * Real.cos γ_R - dot2 (Jvec e0_R) (capZ capBc) * Real.sin γ_R :=
  sub_pos.mp (pos_of_inIv (inIv_sub (rotated_gamma_in end_in) (inIv_sub inIv_half eps_in)) (by decide +kernel))

lemma b_tan_start : 2 * Real.sqrt ε_R < -dot2 (Jvec e0_R) Ue_R :=
  sub_pos.mp (pos_of_inIv (inIv_sub (inIv_neg (inIv_v2Dot (inVec2_J e0_in) Ue_in))
    (inIv_mul inIv_two (inIv_sqrt eps_in (by decide +kernel)))) (by decide +kernel))
lemma b_tan_end : 2 * Real.sqrt ε_R < -dot2 (Jvec e0_R) (capZ capBc) :=
  sub_pos.mp (pos_of_inIv (inIv_sub (inIv_neg (inIv_v2Dot (inVec2_J e0_in) end_in))
    (inIv_mul inIv_two (inIv_sqrt eps_in (by decide +kernel)))) (by decide +kernel))

end C13b.ZG.CapCert





