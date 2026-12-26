/- Adapted from G. Du's C_13b upper-bound formalization (Apache-2.0).
   Modified for the three-orientation rational 499-gon. See NOTICE. -/
module

public import LebesgueCover.AutoBounds
public import LebesgueCover.CapDefs

@[expose] public section

open Set Real Complex

namespace C13b.ZG

set_option maxHeartbeats 1300000
set_option maxRecDepth 6000

private lemma eq_zero_of_dot2_zero {n1 n2 v : Plane} (hcr : cross2 n1 n2 ≠ 0)
    (h1 : dot2 n1 v = 0) (h2 : dot2 n2 v = 0) : v = 0 := by
  simp only [dot2, cross2] at hcr h1 h2
  apply Complex.ext
  · have : (n1.re * n2.im - n1.im * n2.re) * v.re = 0 := by linear_combination n2.im * h1 - n1.im * h2
    exact (mul_eq_zero.mp this).resolve_left hcr
  · have : (n1.re * n2.im - n1.im * n2.re) * v.im = 0 := by linear_combination -n2.re * h1 + n1.re * h2
    exact (mul_eq_zero.mp this).resolve_left hcr

lemma cone_dot_nonpos {n1 n2 n v : Plane}
    (h12 : 0 < cross2 n1 n2) (h1 : 0 ≤ cross2 n1 n) (h2 : 0 ≤ cross2 n n2)
    (hv1 : dot2 n1 v ≤ 0) (hv2 : dot2 n2 v ≤ 0) : dot2 n v ≤ 0 := by
  have hid : cross2 n1 n2 * dot2 n v = cross2 n n2 * dot2 n1 v + cross2 n1 n * dot2 n2 v := by
    simp [cross2, dot2]; ring
  nlinarith only [hid, h12, h1, h2, hv1, hv2]

lemma dot2_arc_pt {P C : Plane} (h : ‖P - C‖ = 1) :
    dot2 (P - C) P = 1 + dot2 (P - C) C := by
  have := dot2_sub_right (P - C) P C
  rw [dot2_self, h, one_pow] at this; linarith


/-- Radial interpolation to a chord, preserving strict room in every unit disk. -/
lemma radial_chord {M : Set Plane} (hM : IsOrbiform M) (hsub : M ⊆ regHex)
    {A B l r n : Plane} (hn : n = -Jvec (B-A)) (hp : 0 < dot2 n A)
    (hl : dot2 l (B-A) < 0) (hr : 0 < dot2 r (B-A))
    (hA : ∀ z ∈ M, dot2 l z ≤ dot2 l A) (hB : ∀ z ∈ M, dot2 r z ≤ dot2 r B)
    {z : Plane} (hz : z ∈ M) (hexit : dot2 n A < dot2 n z) :
    ∃ y ∈ M, (∃ s ∈ Set.Icc (0 : ℝ) 1, y = A + s • (B-A)) ∧
      ∀ w ∈ M, ∀ v : Plane, ‖v‖ = 1 → dot2 v (y-w) < 1 := by
  let a := dot2 n A / dot2 n z
  have hzpos := hp.trans hexit
  have ha : 0 < a := div_pos hp hzpos
  have ha1 : a < 1 := (div_lt_one hzpos).mpr hexit
  let y := a • z
  have hy : y ∈ M := by
    have hg := hM.convex (zero_mem_of_regHex hM hsub) hz
        (sub_nonneg.mpr ha1.le) ha.le (sub_add_cancel (1 : ℝ) a)
    simpa only [smul_zero, zero_add] using hg
  have hyline : dot2 n y = dot2 n A := by
    rw [show y = a • z from rfl, dot2_smul_right]
    exact div_mul_cancel₀ _ hzpos.ne'
  refine ⟨y,hy,?_,?_⟩
  · let s := dot2 l (y-A) / dot2 l (B-A)
    have hs : 0 ≤ s :=
      div_nonneg_of_nonpos (by rw [dot2_sub_right]; exact sub_nonpos.mpr (hA y hy)) hl.le
    have hcr : 0 < cross2 l n := by
      have hi : cross2 l n = -dot2 l (B-A) := by rw [hn]; simp [cross2, dot2, Jvec]; ring
      rw [hi]
      exact neg_pos.mpr hl
    have hy' : y = A + s • (B - A) := by
      have hd : y-A - s • (B-A) = 0 := by
        apply eq_zero_of_dot2_zero hcr.ne'
        · rw [dot2_sub_right, dot2_smul_right, show s * dot2 l (B-A) = dot2 l (y-A) from
            div_mul_cancel₀ _ hl.ne, sub_self]
        · have hp0 : dot2 n (B-A) = 0 := by rw [hn, dot2_neg_left, dot2_Jvec_self, neg_zero]
          rw [dot2_sub_right, dot2_smul_right, hp0, mul_zero, sub_zero, dot2_sub_right, hyline, sub_self]
      exact by rw [← sub_eq_zero.mp hd]; ring
    have hs1 : s ≤ 1 := by
      have hm := hB y hy
      rw [hy', dot2_add_right, dot2_smul_right] at hm
      have hi : s * dot2 r (B-A) ≤ 1 * dot2 r (B-A) := by
        rw [one_mul]
        have hi := dot2_sub_right r B A
        linarith only [hm,hi]
      exact le_of_mul_le_mul_right hi hr
    exact ⟨s,⟨hs,hs1⟩,hy'⟩
  · intro w hw v hv
    have h1 := dot2_sub_le_one hM hv hz hw
    have h3 : 1 < Real.sqrt 3 := by
      nlinarith only [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3),Real.sqrt_nonneg (3 : ℝ)]
    have hw1 : dot2 v (-w) < 1 := by
      refine lt_of_le_of_lt (dot2_le_norm_of_unit hv _) ?_
      rw [norm_neg]
      exact (regHex_norm_le (hsub hw)).trans_lt ((div_lt_one (by linarith only [h3] : 0 < Real.sqrt 3)).mpr h3)
    have h2 := mul_lt_mul_of_pos_left hw1 (sub_pos.mpr ha1)
    have h4 := mul_le_mul_of_nonneg_left h1 ha.le
    rw [show y = a • z from rfl, dot2_sub_right, dot2_smul_right]
    rw [dot2_neg_right] at h2
    rw [dot2_sub_right] at h4
    linarith only [h2,h4]

private lemma lower_left_gamma {M : Set Plane} (hM : IsOrbiform M) {d : ℝ}
    (hMdu : M_R d + u_R ∈ M) (hd_lt : d < -s0_R) {x : Plane} (hx : x ∈ M)
    (hxp : 1 / 2 ≤ dot2 (-p_R) x) : dot2 (Jvec f_R) (x - R0_R) < 0 := by
  obtain ⟨_, hly, hlf, hldet⟩ := ll_chord_ineqs
  have hcs := pf_pos
  set α := dot2 f_R (x - R0_R); set γ := dot2 (Jvec f_R) (x - R0_R)
  have hproj : 0 ≤ dot2 (-p_R) f_R * α + γ * dot2 (-p_R) (Jvec f_R) := by
    have h1 : 0 ≤ dot2 (-p_R) (x - R0_R) := by rw [dot2_sub_right, dot2_neg_p_R0 hcs.ne']; linarith
    have hd := ortho_decomp norm_f_R (x - R0_R)
    have h2 := congrArg (dot2 (-p_R)) hd
    rw [dot2_add_right, dot2_smul_right, dot2_smul_right] at h2; linarith
  by_contra hgnn; push Not at hgnn
  have hld : 0 ≤ dot2 l_R (x - R0_R) := by
    have hd := ortho_decomp norm_f_R (x - R0_R)
    have h2 := congrArg (dot2 l_R) hd
    rw [dot2_add_right, dot2_smul_right, dot2_smul_right] at h2
    have h3 : 0 ≤ dot2 (-p_R) f_R * (α * dot2 l_R f_R + γ * dot2 l_R (Jvec f_R)) := by
      have hid : dot2 (-p_R) f_R * (α * dot2 l_R f_R + γ * dot2 l_R (Jvec f_R)) =
          (dot2 (-p_R) f_R * α + γ * dot2 (-p_R) (Jvec f_R)) * dot2 l_R f_R +
          γ * (dot2 l_R (Jvec f_R) * dot2 (-p_R) f_R - dot2 l_R f_R * dot2 (-p_R) (Jvec f_R)) := by ring
      nlinarith only [hid, hproj, hlf, hgnn, hldet]
    nlinarith only [h2, h3, hcs]
  have h1 := dot2_sub_le_one hM norm_l hx hMdu
  have hsp : x - (M_R d + u_R) = (x - R0_R) + l_R + (Zs_R - (M_R d + u_R)) := by simp only [l_R]; ring
  rw [hsp, dot2_add_right, dot2_add_right] at h1
  have hll : dot2 l_R l_R = 1 := by rw [dot2_self, norm_l, one_pow]
  have hzd : dot2 l_R (Zs_R - (M_R d + u_R)) = l_R.im * (-s0_R - d) := by
    simp only [dot2, Zs_R, M_R, u_R, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im]; ring
  nlinarith only [h1, hld, hll, hzd, hly, hd_lt]


lemma lower_left_conseq {M : Set Plane} (hM : IsOrbiform M) (hsub : M ⊆ regHex)
    (hCp : hAng M (-Real.pi / 6 + σ_R) ≤ 1 / 2)
    (hEp : hAng M (-5 * Real.pi / 6 + σ_R) ≤ 1 / 2)
    (hLL : LeavesLL M) :
    (∃ x ∈ M, ∃ u ∈ Set.Icc (0 : ℝ) 1, x = Ue_R + u • (Te_R - Ue_R)) ∧
    1 / 2 < hAng M (-5 * Real.pi / 6 - σ_R) ∧
    (∀ x ∈ M, 1 / 2 ≤ dot2 (-p_R) x → dot2 (Jvec f_R) (x - R0_R) < 0) ∧
    hAng M (-Real.pi / 6 - σ_R) < 1 / 2 := by
  obtain ⟨d,b,c,hC⟩ := HexContacts.exist hM hsub
  have hMdu := hC.posU
  have ht := trimmed_of_cuts hM hsub hC hCp hEp
  obtain ⟨z,hz,hgt⟩ := hLL
  obtain ⟨hUZTe, hTZUe, _, _, hEmU, hEmT, _, _, _, _, hTeU, _⟩ := ll_ineqs
  have hUZ : dot2 nUZ_R Ue_R = dUZ_R := dot2_arc_pt norm_nUZ
  have hTZ : dot2 nTZ_R Te_R = dTZ_R := dot2_arc_pt norm_nTZ
  have hl : dot2 nUZ_R (Te_R-Ue_R) < 0 := by rw [dot2_sub_right,hUZ]; exact sub_neg.mpr hUZTe
  have hr : 0 < dot2 nTZ_R (Te_R-Ue_R) := by rw [dot2_sub_right,hTZ]; exact sub_pos.mpr hTZUe
  obtain ⟨y,hy,⟨s,hs,hs'⟩,hdeep⟩ := radial_chord hM hsub (n:=nLL_R) rfl
    (pos_of_inIv dLL_in (by decide +kernel)) hl hr
    (fun v hv => by rw [hUZ]; exact ht.uz v hv)
    (fun v hv => by rw [hTZ]; exact ht.tz v hv) hz hgt
  have hEm : 1 / 2 < hAng M (-5 * Real.pi / 6 - σ_R) := by
    rw [hAng, ← Eminus_R_eq]
    apply lt_of_lt_of_le _ (hM.dot2_le_supportFn _ hy)
    rw [hs', dot2_add_right, dot2_smul_right, dot2_sub_right]
    rcases hs.1.eq_or_lt with heq | hspos
    · rw [← heq, zero_mul, add_zero]
      exact hEmU
    · linarith only [mul_lt_mul_of_pos_left hEmT hspos,
        mul_le_mul_of_nonneg_left hEmU.le (sub_nonneg.mpr hs.2)]
  have hd_lt : d < -s0_R := by
    let v := Te_R - Zs_R
    have hv : v.im < 0 := neg_of_inIv (inVec2_sub Te_in Zs_in).2 (by decide +kernel)
    have h1 := hdeep _ hMdu v norm_Te_sub_Zs
    have he : dot2 v (y-Te_R) = (1-s)*dot2 v (Ue_R-Te_R) := by
      rw [hs', dot2_sub_right, dot2_add_right, dot2_smul_right, dot2_sub_right, dot2_sub_right]
      ring
    have hy0 : 0 ≤ dot2 v (y-Te_R) := by
      rw [he]
      exact mul_nonneg (sub_nonneg.mpr hs.2) hTeU.le
    have h2 : dot2 v v = 1 := by rw [dot2_self, show ‖v‖ = 1 from norm_Te_sub_Zs, one_pow]
    have h3 : dot2 v (Zs_R - (M_R d + u_R)) = v.im * (-s0_R - d) := by
      simp only [dot2, Zs_R, M_R, u_R, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im]
      ring
    have h4 : y - (M_R d + u_R) = (y-Te_R) + v + (Zs_R - (M_R d + u_R)) := by dsimp [v]; ring
    rw [h4,dot2_add_right,dot2_add_right,h2,h3] at h1
    by_contra hnd
    have h5 := mul_nonneg_of_nonpos_of_nonpos hv.le (sub_nonpos.mpr (le_of_not_gt hnd))
    linarith only [h1,h5,hy0]
  have hgam : ∀ x ∈ M, 1 / 2 ≤ dot2 (-p_R) x → dot2 (Jvec f_R) (x - R0_R) < 0 :=
    fun x hx hxp => lower_left_gamma hM hMdu hd_lt hx hxp
  have hCm : hAng M (-Real.pi / 6 - σ_R) < 1 / 2 := by
    have hFp_ge : 1 / 2 ≤ hAng M (5 * Real.pi / 6 + σ_R) := by
      have hcw := hM.hAng_add_pi (-Real.pi / 6 + σ_R)
      rw [show -Real.pi / 6 + σ_R + Real.pi = 5 * Real.pi / 6 + σ_R by ring] at hcw; linarith only [hcw, hCp]
    obtain ⟨x, hx, hxd, _⟩ := hM.exists_support_point (-p_R)
    have hxp : 1 / 2 ≤ dot2 (-p_R) x := by rw [hxd, neg_p_R_eq_Fp]; exact hFp_ge
    have hg := hgam x hx hxp
    have hfm := Fminus_dot_sub_Fplus (x - R0_R)
    have hR0_eq : dot2 (unitVec (5 * Real.pi / 6 - σ_R)) R0_R = dot2 (-p_R) R0_R := by
      have h := Fminus_dot_sub_Fplus R0_R
      have hJ0 : dot2 (Jvec f_R) R0_R = 0 := by rw [R0_R, dot2_smul_right, dot2_Jvec_self, mul_zero]
      rw [hJ0, mul_zero] at h; linarith only [h]
    rw [dot2_sub_right, dot2_sub_right] at hfm
    have hfm_gt : 1 / 2 < dot2 (unitVec (5 * Real.pi / 6 - σ_R)) x := by
      nlinarith only [hfm, hR0_eq, hxp, hg, ll_chord_ineqs.1]
    have hfm_s : 1 / 2 < hAng M (5 * Real.pi / 6 - σ_R) := lt_of_lt_of_le hfm_gt (hM.dot2_le_supportFn _ hx)
    have hcw := hM.hAng_add_pi (-Real.pi / 6 - σ_R)
    rw [show -Real.pi / 6 - σ_R + Real.pi = 5 * Real.pi / 6 - σ_R by ring] at hcw; linarith only [hcw, hfm_s]

  exact ⟨⟨y,hy,s,hs,hs'⟩,hEm,hgam,hCm⟩

lemma lower_exit_pack {M : Set Plane} (hM : IsOrbiform M) (hsub : M ⊆ regHex)
    (hCp : hAng M (-Real.pi / 6 + σ_R) ≤ 1 / 2)
    (hEp : hAng M (-5 * Real.pi / 6 + σ_R) ≤ 1 / 2)
    (hAm : 1 / 2 ≤ hAng M (Real.pi / 2 - σ_R)) (hLL : LeavesLL M) :
    LowerExit M := by
  exact ⟨(lower_left_conseq hM hsub hCp hEp hLL).1,
    by rw [Aminus_R_eq]; exact hAm,
    by rw [p_R_eq_Cp]; exact hCp, by rw [neg_q_R_eq_Ep]; exact hEp⟩

end C13b.ZG
