/- Adapted from G. Du's C_13b upper-bound formalization (Apache-2.0).
   Modified for the three-orientation rational 499-gon. See NOTICE. -/
module

public import LebesgueCover.Pairing

@[expose] public section

open Set Real Complex

namespace C13b.ZG

set_option maxHeartbeats 1300000
set_option maxRecDepth 6000

private lemma hAng_eq_of_mod_two_pi {M : Set Plane} {α β : ℝ} (k : ℤ) (h : α = β + k * (2 * Real.pi)) :
    hAng M α = hAng M β := by
  unfold hAng; congr 1; rw [h]
  apply Complex.ext <;> simp [unitVec, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]

private lemma hAng_opp {M : Set Plane} (hM : IsOrbiform M) {α β : ℝ} (k : ℤ)
    (h : α + Real.pi = β + k * (2 * Real.pi)) : hAng M α + hAng M β = 1 := by
  rw [← hAng_eq_of_mod_two_pi k h]; exact hM.hAng_add_pi α

private lemma choose_rot_Cp_Ep {M : Set Plane} (hM : IsOrbiform M) :
    ∃ k : ℤ, hAng (rotIso (k * (Real.pi / 3)) '' M) (-Real.pi / 6 + σ_R) ≤ 1 / 2 ∧
             hAng (rotIso (k * (Real.pi / 3)) '' M) (-5 * Real.pi / 6 + σ_R) ≤ 1 / 2 := by
  by_cases h1 : hAng M (-Real.pi / 6 + σ_R) ≤ 1 / 2 ∧ hAng M (-5 * Real.pi / 6 + σ_R) ≤ 1 / 2
  · refine ⟨0, ?_, ?_⟩ <;> rw [hM.hAng_rot]
    · rw [hAng_eq_of_mod_two_pi (β := -Real.pi / 6 + σ_R) 0 (by push_cast; ring)]; exact h1.1
    · rw [hAng_eq_of_mod_two_pi (β := -5 * Real.pi / 6 + σ_R) 0 (by push_cast; ring)]; exact h1.2
  by_cases h2 : hAng M (Real.pi / 2 + σ_R) ≤ 1 / 2 ∧ hAng M (-Real.pi / 6 + σ_R) ≤ 1 / 2
  · refine ⟨-2, ?_, ?_⟩ <;> rw [hM.hAng_rot]
    · rw [hAng_eq_of_mod_two_pi (β := Real.pi / 2 + σ_R) 0 (by push_cast; ring)]; exact h2.1
    · rw [hAng_eq_of_mod_two_pi (β := -Real.pi / 6 + σ_R) 0 (by push_cast; ring)]; exact h2.2
  by_cases h3 : hAng M (-5 * Real.pi / 6 + σ_R) ≤ 1 / 2 ∧ hAng M (Real.pi / 2 + σ_R) ≤ 1 / 2
  · refine ⟨2, ?_, ?_⟩ <;> rw [hM.hAng_rot]
    · rw [hAng_eq_of_mod_two_pi (β := -5 * Real.pi / 6 + σ_R) 0 (by push_cast; ring)]; exact h3.1
    · rw [hAng_eq_of_mod_two_pi (β := Real.pi / 2 + σ_R) (-1) (by push_cast; ring)]; exact h3.2
  have hopp : ∀ α β : ℝ, (m : ℤ) → α + Real.pi = β + m * (2 * Real.pi) →
      1 / 2 < hAng M α → hAng M β ≤ 1 / 2 := fun α β m hm hgt => by linarith [hAng_opp hM m hm]
  rcases lt_or_ge (1 / 2) (hAng M (-Real.pi / 6 + σ_R)) with hCgt | hCle
  · rcases lt_or_ge (1 / 2) (hAng M (-5 * Real.pi / 6 + σ_R)) with hEgt | hEle
    · refine ⟨3, ?_, ?_⟩ <;> rw [hM.hAng_rot]
      · exact hopp (-Real.pi / 6 + σ_R) _ 1 (by push_cast; ring) hCgt
      · exact hopp (-5 * Real.pi / 6 + σ_R) _ 1 (by push_cast; ring) hEgt
    · have hAgt : 1 / 2 < hAng M (Real.pi / 2 + σ_R) := by by_contra h; push Not at h; exact h3 ⟨hEle, h⟩
      refine ⟨1, ?_, ?_⟩ <;> rw [hM.hAng_rot]
      · exact hopp (Real.pi / 2 + σ_R) _ 1 (by push_cast; ring) hAgt
      · exact hopp (-Real.pi / 6 + σ_R) _ 1 (by push_cast; ring) hCgt
  · have hEgt : 1 / 2 < hAng M (-5 * Real.pi / 6 + σ_R) := by by_contra h; push Not at h; exact h1 ⟨hCle, h⟩
    have hAgt : 1 / 2 < hAng M (Real.pi / 2 + σ_R) := by by_contra h; push Not at h; exact h2 ⟨h, hCle⟩
    refine ⟨-1, ?_, ?_⟩ <;> rw [hM.hAng_rot]
    · exact hopp (-5 * Real.pi / 6 + σ_R) _ 0 (by push_cast; ring) hEgt
    · exact hopp (Real.pi / 2 + σ_R) _ 1 (by push_cast; ring) hAgt

private lemma cos_five_pi_div_three : Real.cos (2 * (5 * Real.pi / 6)) = 1 / 2 := by
  rw [show 2 * (5 * Real.pi / 6) = 2 * Real.pi / 3 + Real.pi by ring, Real.cos_add_pi, cos_two_pi_div_three, neg_neg]

private lemma sin_five_pi_div_three : Real.sin (2 * (5 * Real.pi / 6)) = -(Real.sqrt 3 / 2) := by
  rw [show 2 * (5 * Real.pi / 6) = 2 * Real.pi / 3 + Real.pi by ring, Real.sin_add_pi, sin_two_pi_div_three]

private lemma refl_f_dot_Jf (x : Plane) :
    dot2 (Jvec f_R) (reflIso (5 * Real.pi / 6) x) = -dot2 (Jvec f_R) x := by
  have hs : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  simp only [dot2, Jvec, f_R, r3h, reflIso_apply, unitVec, cos_five_pi_div_three, sin_five_pi_div_three,
    Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im]
  ring_nf; rw [hs]; ring

private lemma refl_f_fix_R0 : reflIso (5 * Real.pi / 6) R0_R = R0_R := by
  have hs : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  apply Complex.ext
  · simp only [R0_R, f_R, r3h, reflIso_apply, unitVec, cos_five_pi_div_three, sin_five_pi_div_three,
      Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.conj_re, Complex.conj_im]
    ring
  · simp only [R0_R, f_R, r3h, reflIso_apply, unitVec, cos_five_pi_div_three, sin_five_pi_div_three,
      Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.conj_re, Complex.conj_im]
    ring_nf; rw [hs]; ring

private lemma refl_f_sub (x y : Plane) :
    reflIso (5 * Real.pi / 6) x - reflIso (5 * Real.pi / 6) y = reflIso (5 * Real.pi / 6) (x - y) := by
  simp only [reflIso_apply, map_sub, mul_sub]


/-- Failure of all placements in a centered frame forces one of two paired events. -/
theorem classify_failure {M : Set Plane} (hM : IsOrbiform M) (hsub : M ⊆ regHex)
    (hfail : ¬ Covers (exactPolySet planes499) M) :
    ∃ k : ℤ, DoubleUpper (rotIso (k * (Real.pi/3)) '' M) ∨
      DoubleLower (rotIso (k * (Real.pi/3)) '' M) := by
  obtain ⟨k, hCp0, hEp0⟩ := choose_rot_Cp_Ep hM
  set g0 := rotIso ((k : ℝ) * (Real.pi / 3))
  set O := g0 '' M
  have hO : IsOrbiform O := hM.image_isometry g0
  have hOsub : O ⊆ regHex := by rintro _ ⟨x, hx, rfl⟩; exact rotIso_k_pi_div_three_regHex k (hsub hx)

  have done_of : ∀ g : Plane ≃ᵢ Plane, g '' O ⊆ exactPolySet planes499 → False :=
    fun g hg => hfail ⟨g0.trans g, by rintro _ ⟨x,hx,rfl⟩; exact hg ⟨g0 x,⟨x,hx,rfl⟩,rfl⟩⟩
  refine ⟨k,?_⟩
  by_cases hLL : LeavesLL O
  · obtain ⟨_, hEm, hgam, hCm⟩ := lower_left_conseq hO hOsub hCp0 hEp0 hLL
    by_cases hAm : hAng O (Real.pi / 2 - σ_R) ≤ 1 / 2
    · set g1 := reflIso (5 * Real.pi / 6)
      have h1 : IsOrbiform (g1 '' O) := hO.image_isometry g1
      have h1sub : g1 '' O ⊆ regHex := by
        rintro _ ⟨x, hx, rfl⟩
        change reflIso (5 * Real.pi / 6) x ∈ regHex
        rw [show (5 * Real.pi / 6 : ℝ) = ((5 : ℤ) : ℝ) * (Real.pi / 6) by push_cast; ring]
        exact reflIso_k_pi_div_six_regHex 5 (hOsub hx)
      have h1Cp : hAng (g1 '' O) (-Real.pi / 6 + σ_R) ≤ 1 / 2 := by
        rw [hO.hAng_refl, hAng_eq_of_mod_two_pi (β := -Real.pi / 6 - σ_R) 1 (by push_cast; ring)]; exact hCm.le
      have h1Ep : hAng (g1 '' O) (-5 * Real.pi / 6 + σ_R) ≤ 1 / 2 := by
        rw [hO.hAng_refl, hAng_eq_of_mod_two_pi (β := Real.pi / 2 - σ_R) 1 (by push_cast; ring)]; exact hAm
      have h1Cm : hAng (g1 '' O) (-Real.pi / 6 - σ_R) ≤ 1 / 2 := by
        rw [hO.hAng_refl, hAng_eq_of_mod_two_pi (β := -Real.pi / 6 + σ_R) 1 (by push_cast; ring)]; exact hCp0
      exfalso; refine done_of g1 (covered_of_no_exit h1 h1sub h1Cp h1Ep ?_ ?_)
      · intro h1LL
        have h1gam := (lower_left_conseq h1 h1sub h1Cp h1Ep h1LL).2.2.1
        obtain ⟨x, hx, hxd, _⟩ := hO.exists_support_point (-p_R)
        have hFp_ge : 1 / 2 ≤ hAng O (5 * Real.pi / 6 + σ_R) := by
          linarith [hAng_opp hO (α := -Real.pi / 6 + σ_R) (β := 5 * Real.pi / 6 + σ_R) 0 (by ring)]
        have hxp : 1 / 2 ≤ dot2 (-p_R) x := by rw [hxd, neg_p_R_eq_Fp]; exact hFp_ge
        have hgx := hgam x hx hxp
        have h1x : 1 / 2 ≤ dot2 (-p_R) (g1 x) := by
          rw [neg_p_R_eq_Fp, dot2_unitVec_reflIso,
              show 2 * (5 * Real.pi / 6) - (5 * Real.pi / 6 + σ_R) = 5 * Real.pi / 6 - σ_R by ring]
          have hfm := Fminus_dot_sub_Fplus (x - R0_R)
          have hR0 : dot2 (unitVec (5 * Real.pi / 6 - σ_R)) R0_R = dot2 (-p_R) R0_R := by
            have h := Fminus_dot_sub_Fplus R0_R
            have hJ0 : dot2 (Jvec f_R) R0_R = 0 := by rw [R0_R, dot2_smul_right, dot2_Jvec_self, mul_zero]
            rw [hJ0, mul_zero] at h; linarith only [h]
          rw [dot2_sub_right, dot2_sub_right] at hfm
          nlinarith only [hfm, hR0, hxp, hgx, ll_chord_ineqs.1]
        have hgx1 := h1gam (g1 x) ⟨x, hx, rfl⟩ h1x
        rw [← refl_f_fix_R0, refl_f_sub, refl_f_dot_Jf] at hgx1; linarith
      · intro h1Top; linarith [(top_conseq h1 h1sub h1Cp h1Ep h1Top).1]
    · push Not at hAm
      by_cases hAp : hAng O (Real.pi / 2 + σ_R) ≤ 1 / 2
      · set g1 := rotIso (2 * Real.pi / 3)
        have h1 : IsOrbiform (g1 '' O) := hO.image_isometry g1
        have h1sub : g1 '' O ⊆ regHex := by
          rintro _ ⟨x, hx, rfl⟩
          change rotIso (2 * Real.pi / 3) x ∈ regHex
          rw [show (2 * Real.pi / 3 : ℝ) = ((2 : ℤ) : ℝ) * (Real.pi / 3) by push_cast; ring]
          exact rotIso_k_pi_div_three_regHex 2 (hOsub hx)
        have h1Cp : hAng (g1 '' O) (-Real.pi / 6 + σ_R) ≤ 1 / 2 := by
          rw [hO.hAng_rot, show -Real.pi / 6 + σ_R - 2 * Real.pi / 3 = -5 * Real.pi / 6 + σ_R by ring]; exact hEp0
        have h1Ep : hAng (g1 '' O) (-5 * Real.pi / 6 + σ_R) ≤ 1 / 2 := by
          rw [hO.hAng_rot, hAng_eq_of_mod_two_pi (β := Real.pi / 2 + σ_R) (-1) (by push_cast; ring)]; exact hAp
        have h1Cm : 1 / 2 < hAng (g1 '' O) (-Real.pi / 6 - σ_R) := by
          rw [hO.hAng_rot, show -Real.pi / 6 - σ_R - 2 * Real.pi / 3 = -5 * Real.pi / 6 - σ_R by ring]; exact hEm
        have h1Am : hAng (g1 '' O) (Real.pi / 2 - σ_R) < 1 / 2 := by
          rw [hO.hAng_rot, show Real.pi / 2 - σ_R - 2 * Real.pi / 3 = -Real.pi / 6 - σ_R by ring]; exact hCm
        exfalso; refine done_of g1 (covered_of_no_exit h1 h1sub h1Cp h1Ep ?_ ?_)
        · intro h1LL; linarith [(lower_left_conseq h1 h1sub h1Cp h1Ep h1LL).2.2.2]
        · intro h1Top; linarith [(top_conseq h1 h1sub h1Cp h1Ep h1Top).2]
      · push Not at hAp
        set g1 := reflIso (2 * Real.pi / 3)
        have h1 : IsOrbiform (g1 '' O) := hO.image_isometry g1
        have h1sub : g1 '' O ⊆ regHex := by
          rintro _ ⟨x, hx, rfl⟩
          change reflIso (2 * Real.pi / 3) x ∈ regHex
          rw [show (2 * Real.pi / 3 : ℝ) = ((4 : ℤ) : ℝ) * (Real.pi / 6) by push_cast; ring]
          exact reflIso_k_pi_div_six_regHex 4 (hOsub hx)
        have h1Cp : hAng (g1 '' O) (-Real.pi / 6 + σ_R) ≤ 1 / 2 := by
          rw [hO.hAng_refl]
          linarith [hAng_opp hO (α := Real.pi / 2 - σ_R) (β := 2 * (2 * Real.pi / 3) - (-Real.pi / 6 + σ_R)) 0 (by ring)]
        have h1Ep : hAng (g1 '' O) (-5 * Real.pi / 6 + σ_R) ≤ 1 / 2 := by
          rw [hO.hAng_refl]
          linarith [hAng_opp hO (α := -5 * Real.pi / 6 - σ_R) (β := 2 * (2 * Real.pi / 3) - (-5 * Real.pi / 6 + σ_R)) (-1) (by push_cast; ring)]
        have h1Cm : hAng (g1 '' O) (-Real.pi / 6 - σ_R) < 1 / 2 := by
          rw [hO.hAng_refl]
          linarith [hAng_opp hO (α := Real.pi / 2 + σ_R) (β := 2 * (2 * Real.pi / 3) - (-Real.pi / 6 - σ_R)) 0 (by ring)]

        have h1Am : 1 / 2 ≤ hAng (g1 '' O) (Real.pi / 2 - σ_R) := by
          rw [hO.hAng_refl]
          linarith only [hCp0, hAng_opp hO (α := -Real.pi / 6 + σ_R)
            (β := 2 * (2 * Real.pi / 3) - (Real.pi / 2 - σ_R)) 0 (by ring)]
        have h1L : LeavesLL (g1 '' O) := by
          by_contra hn
          refine done_of g1 (covered_of_no_exit h1 h1sub h1Cp h1Ep hn ?_)
          intro h1Top
          linarith only [h1Cm,(top_conseq h1 h1sub h1Cp h1Ep h1Top).1]
        exact Or.inr ⟨lower_exit_pack hO hOsub hCp0 hEp0 hAm.le hLL,
          lower_exit_pack h1 h1sub h1Cp h1Ep h1Am h1L⟩
  · by_cases hTop : LeavesTop O
    · obtain ⟨hCm, hAm⟩ := top_conseq hO hOsub hCp0 hEp0 hTop
      set gS := reflIso (Real.pi / 3)
      have hS : IsOrbiform (gS '' O) := hO.image_isometry gS
      have hSsub : gS '' O ⊆ regHex := by rintro _ ⟨u, hu, rfl⟩; exact reflIso_pi_div_three_regHex (hOsub hu)
      have hSCp : hAng (gS '' O) (-Real.pi / 6 + σ_R) ≤ 1 / 2 := by
        rw [hO.hAng_refl]
        linarith [hAng_opp hO (α := -Real.pi / 6 - σ_R) (β := 2 * (Real.pi / 3) - (-Real.pi / 6 + σ_R)) 0 (by ring)]
      have hSEp : hAng (gS '' O) (-5 * Real.pi / 6 + σ_R) ≤ 1 / 2 := by
        rw [hO.hAng_refl]
        linarith [hAng_opp hO (α := Real.pi / 2 - σ_R) (β := 2 * (Real.pi / 3) - (-5 * Real.pi / 6 + σ_R)) 0 (by ring)]
      have hSCm : 1 / 2 ≤ hAng (gS '' O) (-Real.pi / 6 - σ_R) := by
        rw [hO.hAng_refl]
        linarith [hAng_opp hO (α := -Real.pi / 6 + σ_R) (β := 2 * (Real.pi / 3) - (-Real.pi / 6 - σ_R)) 0 (by ring)]

      have hSTop : LeavesTop (gS '' O) := by
        by_contra hn
        refine done_of gS (covered_of_no_exit hS hSsub hSCp hSEp ?_ hn)
        intro hSLL
        linarith only [hSCm,(lower_left_conseq hS hSsub hSCp hSEp hSLL).2.2.2]
      exact Or.inl (upper_pair hO hOsub hCp0 hEp0 hTop hSCp hSEp hSTop)
    · exact False.elim (hfail ⟨g0,covered_of_no_exit hO hOsub hCp0 hEp0 hLL hTop⟩)

end C13b.ZG
