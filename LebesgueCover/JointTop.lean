module

public import LebesgueCover.AutoBounds

@[expose] public section

open Set Real Complex

namespace C13b.ZG

set_option maxHeartbeats 1300000
set_option maxRecDepth 6000


/- Simultaneous restrictions on a point z in M and a point x in S(M).
Five disk projections and one half-plane are added, retaining the residual terms
for the two point variables and the three contact coordinates. -/
abbrev Coef2 := Int × Int
abbrev Joint := Coef2 × Coef2 × Coef2 × Coef2 × Coef2 × Int

def ptIv (i : Coef2) : Vec2Iv := ((i.1,i.1),(i.2,i.2))
noncomputable def ptR (i : Coef2) : Plane :=
  ⟨(i.1 : ℝ) / (ONE : ℝ), (i.2 : ℝ) / (ONE : ℝ)⟩
lemma pt_in (i : Coef2) : inVec2 (ptR i) (ptIv i) := ⟨⟨le_rfl,le_rfl⟩,⟨le_rfl,le_rfl⟩⟩

def box1 : Iv := (-ONE,ONE)
def box2 : Vec2Iv := (box1,box1)
def boxB : Iv := (-ONE,(ivNeg b0Iv).2)
def boxC : Iv := (-ONE,DaIv.2)

lemma box1_in {x : ℝ} (h : |x| ≤ 1) : inIv x box1 := by
  obtain ⟨h₁,h₂⟩ := abs_le.mp h
  unfold inIv box1
  simp only [Int.cast_neg, neg_div, div_self one_pos_R.ne']
  exact ⟨h₁,h₂⟩

lemma hex_box2 {z : Plane} (hz : z ∈ regHex) : inVec2 z box2 := by
  obtain ⟨hx,hy⟩ := regHex_abs_re_im hz
  exact ⟨box1_in (by linarith only [hx]),box1_in (by linarith only [hy])⟩

lemma hex_unit_proj {z v : Plane} (hz : z ∈ regHex) (hv : ‖v‖ = 1) :
    |dot2 v z| ≤ 1 := by
  have h := abs_dot2_le_norm_mul_norm v z
  rw [hv,one_mul] at h
  have h3 : 1 ≤ Real.sqrt 3 := by
    nlinarith only [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3),Real.sqrt_nonneg (3 : ℝ)]
  exact h.trans ((regHex_norm_le hz).trans ((div_le_one (by linarith only [h3] : 0 < Real.sqrt 3)).mpr h3))

noncomputable def jointVal (P n m s t v : Plane) (r : ℝ)
    (z x : Plane) (b c d : ℝ) : ℝ :=
  let a := ‖n‖ + ‖m‖ + ‖s‖ + ‖t‖ + ‖v‖ - r * dRU_R
  let h := dot2 (n+s) (N_R 0) + dot2 (m+t-v) (L_R 0) + dot2 v (M_R 0)
  let k := dot2 (n-s) j_R * b + dot2 (m-v) k_R * c + (dot2 t k_R + v.im) * d
  let e := dot2 (P-(n+m)) z + dot2 (r • nRU_R - (s+t)) x
  (a+h) + (k+e)

def jointIv (P n m s t v : Vec2Iv) (r : Iv) : Iv :=
  let a := ivSub (ivAdd (ivAdd (ivAdd (ivAdd (vNormIv n) (vNormIv m)) (vNormIv s))
    (vNormIv t)) (vNormIv v)) (ivMul r dRUIv)
  let h := ivAdd (ivAdd (v2Dot (v2Add n s) (NIv ZERO_IV))
    (v2Dot (v2Sub (v2Add m t) v) (LIv ZERO_IV))) (v2Dot v (MIv ZERO_IV))
  let k := ivAdd (ivAdd (ivMul (v2Dot (v2Sub n s) jIv) boxB)
    (ivMul (v2Dot (v2Sub m v) kIv) boxC)) (ivMul (ivAdd (v2Dot t kIv) v.2) box1)
  let e := ivAdd (v2Dot (v2Sub P (v2Add n m)) box2)
    (v2Dot (v2Sub (v2Scale r nRUIv) (v2Add s t)) box2)
  ivAdd (ivAdd a h) (ivAdd k e)

lemma joint_in {P n m s t v z x : Plane} {r b c d : ℝ}
    {iP iN iM iS iT iV : Vec2Iv} {ir : Iv}
    (hP : inVec2 P iP) (hn : inVec2 n iN) (hm : inVec2 m iM)
    (hs : inVec2 s iS) (ht : inVec2 t iT) (hv : inVec2 v iV)
    (hr : inIv r ir) (hz : inVec2 z box2) (hx : inVec2 x box2)
    (hb : inIv b boxB) (hc : inIv c boxC) (hd : inIv d box1) :
    inIv (jointVal P n m s t v r z x b c d) (jointIv iP iN iM iS iT iV ir) := by
  have ha := inIv_sub (inIv_add (inIv_add (inIv_add (inIv_add (inIv_norm2 hn)
    (inIv_norm2 hm)) (inIv_norm2 hs)) (inIv_norm2 ht)) (inIv_norm2 hv)) (inIv_mul hr dRU_in)
  have hh := inIv_add (inIv_add (inIv_v2Dot (inVec2_add hn hs) (N_in inIv_zero))
    (inIv_v2Dot (inVec2_sub (inVec2_add hm ht) hv) (L_in inIv_zero)))
    (inIv_v2Dot hv (M_in inIv_zero))
  have hk := inIv_add (inIv_add (inIv_mul (inIv_v2Dot (inVec2_sub hn hs) j_in) hb)
    (inIv_mul (inIv_v2Dot (inVec2_sub hm hv) k_in) hc))
    (inIv_mul (inIv_add (inIv_v2Dot ht k_in) hv.2) hd)
  have he := inIv_add (inIv_v2Dot (inVec2_sub hP (inVec2_add hn hm)) hz)
    (inIv_v2Dot (inVec2_sub (inVec2_scale hr nRU_in) (inVec2_add hs ht)) hx)
  exact inIv_add (inIv_add ha hh) (inIv_add hk he)


private lemma dotM_delta (v : Plane) (d : ℝ) :
    dot2 v (M_R d) = dot2 v (M_R 0) + v.im * d := by
  simp [dot2, M_R]

theorem joint_le {z x : Plane} {b c d : ℝ} (P n m s t v : Plane) {r : ℝ}
    (hr : 0 ≤ r) (hX : dRU_R ≤ dot2 nRU_R x)
    (hn : ‖z - N_R b‖ ≤ 1) (hm : ‖z - L_R c‖ ≤ 1)
    (hs : ‖x - N_R (-b)‖ ≤ 1) (ht : ‖x - L_R d‖ ≤ 1)
    (hv : ‖L_R c - M_R d‖ ≤ 1) :
    dot2 P z ≤ jointVal P n m s t v r z x b c d := by
  have h₁ := project_disk n hn
  have h₂ := project_disk m hm
  have h₃ := project_disk s hs
  have h₄ := project_disk t ht
  have h₅ := project_disk v hv
  have h₆ := mul_le_mul_of_nonneg_left hX hr
  rw [dot2_sub_right, dotM_delta] at h₅
  simp only [jointVal, N_R, L_R, dot2_sub_right, dot2_add_right, dot2_smul_right,
    dot2_sub_left, dot2_add_left, dot2_smul_left] at h₁ h₂ h₃ h₄ h₅ ⊢
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆]

def testJoint (p : ExactPlane) (data : Joint) : Bool :=
  let (n,m,s,t,v,r) := data
  decide (0 ≤ r) &&
    decide ((jointIv (v2Exact p) (ptIv n) (ptIv m) (ptIv s) (ptIv t) (ptIv v)
      (r,r)).2 ≤ p.2.2)

lemma Trimmed.joint {M : Set Plane} {d b c : ℝ} (h : Trimmed M d b c)
    (hb : b ≤ -b0_R) (hx : LeavesRU (reflIso (Real.pi / 3) '' M))
    {p : ExactPlane} {data : Joint} (htest : testJoint p data = true) :
    M ⊆ exactPlaneSet p := by
  obtain ⟨n,m,s,t,v,r⟩ := data
  simp only [testJoint, Bool.and_eq_true, decide_eq_true_eq] at htest
  have hr : inIv ((r : ℝ)/(ONE : ℝ)) (r,r) := ⟨le_rfl,le_rfl⟩
  have hr' : 0 ≤ (r : ℝ)/(ONE : ℝ) := nonneg_of_inIv hr htest.1
  obtain ⟨x,hx,hxu⟩ := hx
  have hS : IsOrbiform (reflIso (Real.pi / 3) '' M) := h.orb.image_isometry _
  have hSx : x ∈ regHex := by
    obtain ⟨y,hy,rfl⟩ := hx
    exact reflIso_pi_div_three_regHex (h.hex hy)
  have hsn : N_R (-b) ∈ reflIso (Real.pi / 3) '' M := ⟨N_R b, h.ctr.negV, S_R_N b⟩
  have hsl : L_R d ∈ reflIso (Real.pi / 3) '' M := ⟨M_R d, h.ctr.negU, S_R_M d⟩
  have hb₁ : |b| ≤ 1 := by
    have hu := hex_unit_proj (h.hex h.ctr.negV) (show ‖Jvec v_R‖ = 1 from norm_j_R)
    rwa [dot2_Jv_N_R] at hu
  have hc₁ : |c| ≤ 1 := by
    have hu := hex_unit_proj (h.hex h.ctr.negW) norm_k_R
    rwa [dot2_k_L_R] at hu
  have hd₁ : |d| ≤ 1 := by
    have hu := hex_unit_proj (h.hex h.ctr.negU) (show ‖Jvec u_R‖ = 1 by rw [norm_Jvec,norm_u_R])
    rwa [dot2_Ju_M_R] at hu
  have ib : inIv b boxB := ⟨(box1_in hb₁).1, hb.trans (inIv_neg b0_in).2⟩
  have ic : inIv c boxC := ⟨(box1_in hc₁).1, h.leC.trans Da_in.2⟩
  intro z hz
  have hcost := joint_in (planeVec_inVec2 p) (pt_in n) (pt_in m) (pt_in s) (pt_in t) (pt_in v)
    hr (hex_box2 (h.hex hz)) (hex_box2 hSx) ib ic (box1_in hd₁)
  have hu := le_planeOff_of_inIv (p := p) hcost htest.2
  exact (joint_le (planeVec p) (ptR n) (ptR m) (ptR s) (ptR t) (ptR v) hr' hxu.le
    (norm_sub_le_one h.orb hz h.ctr.negV) (norm_sub_le_one h.orb hz h.ctr.negW)
    (norm_sub_le_one hS hx hsn) (norm_sub_le_one hS hx hsl)
    (norm_sub_le_one h.orb h.ctr.negW h.ctr.negU)).trans hu

end C13b.ZG
