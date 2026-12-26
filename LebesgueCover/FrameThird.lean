module

public import LebesgueCover.FrameContacts

@[expose] public section

open Set Real Complex

namespace C13b.ZG

lemma hexDev_horizontal_refl {M : Set Plane} (hM : IsOrbiform M) (t : ℝ) :
    hexDev (reflIso 0 '' M) t = hexDev M (-t) := by
  have h1 := hM.hAng_add_pi (-t - Real.pi / 3)
  have h2 := hM.hAng_add_pi (-t - 2 * Real.pi / 3)
  rw [show -t - Real.pi / 3 + Real.pi = -t + 2 * Real.pi / 3 by ring] at h1
  rw [show -t - 2 * Real.pi / 3 + Real.pi = -t + Real.pi / 3 by ring] at h2
  unfold hexDev
  simp only [hM.hAng_refl, mul_zero, zero_sub]
  rw [show -(t + Real.pi / 3) = -t - Real.pi / 3 by ring,
    show -(t + 2 * Real.pi / 3) = -t - 2 * Real.pi / 3 by ring]
  linarith

lemma hexDev_refl_centeredFrame {M : Set Plane} (hM : IsOrbiform M) (θ z : ℝ) (q : Plane) :
    hexDev (reflIso 0 '' centeredFrame M θ q) z = hexDev M (θ - z) := by
  rw [hexDev_horizontal_refl (centeredFrame_orbiform hM θ q), centeredFrame_hexDev hM]
  congr 1
  ring

lemma exists_paired_balance_root {M : Set Plane} (hM : IsOrbiform M)
    {γ h : ℝ} {q : Plane} (hγ : 2 * γ < Real.pi / 6) (hh0 : 0 ≤ h)
    (hplus : hexDev M (Real.pi / 6 + γ) < 0)
    (h'plus : hexDev (reflIso 0 '' centeredFrame M (Real.pi / 6 + h) q)
      (Real.pi / 6 + γ) < 0) :
    ∃ t t' : ℝ, t ∈ Ioo (γ - h) (Real.pi / 6 - γ) ∧
      t' ∈ Ioo (γ - h) (Real.pi / 6 - γ) ∧ t + t' = Real.pi / 6 - h ∧
      hexDev M (-t) = 0 ∧
      hexDev (reflIso 0 '' centeredFrame M (Real.pi / 6 + h) q) (-t') = 0 := by
  let τ := Real.pi / 6 - γ
  have hi : γ - h ≤ τ := by dsimp [τ]; linarith
  rw [hexDev_refl_centeredFrame hM,
    show Real.pi / 6 + h - (Real.pi / 6 + γ) = -(γ - h) by ring] at h'plus
  have hτ : 0 < hexDev M (-τ) := by
    have ha := IsOrbiform.hexDev_antiperiodic hM (-τ)
    rw [show -τ + Real.pi / 3 = Real.pi / 6 + γ by dsimp [τ]; ring] at ha
    linarith
  have hf : Continuous (fun t : ℝ => hexDev M (-t)) :=
    (IsOrbiform.continuous_hexDev hM).comp continuous_neg
  obtain ⟨t, ht, htz⟩ := intermediate_value_Icc hi hf.continuousOn ⟨h'plus.le, hτ.le⟩
  change hexDev M (-t) = 0 at htz
  have htopen : t ∈ Ioo (γ - h) τ := by
    have hl : γ - h ≠ t := by rintro rfl; linarith
    have hr : t ≠ τ := by rintro rfl; linarith
    exact ⟨lt_of_le_of_ne ht.1 hl, lt_of_le_of_ne ht.2 hr⟩
  let t' := Real.pi / 6 - h - t
  refine ⟨t, t', htopen, ⟨?_, ?_⟩, by dsimp [t']; ring, htz, ?_⟩
  · have := htopen.2
    dsimp [τ, t'] at *
    linarith
  · have := htopen.1
    dsimp [τ, t'] at *
    linarith
  · rw [hexDev_refl_centeredFrame hM,
      show Real.pi / 6 + h - -t' = -t + Real.pi / 3 by dsimp [t']; ring,
      IsOrbiform.hexDev_antiperiodic hM, htz, neg_zero]

lemma paired_frame_image {M : Set Plane} {θ t t' : ℝ} {q₀ q q' : Plane}
    (hangle : θ + t + t' = Real.pi / 3) :
    centeredFrame (reflIso 0 '' centeredFrame M θ q₀) (-t') q' =
      transIso (rotIso t' (reflIso 0 q₀) + q' - reflIso (Real.pi / 6) q) ''
        (reflIso (Real.pi / 6) '' centeredFrame M (-t) q) := by
  simp only [centeredFrame, Set.image_image, neg_neg]
  congr 1
  funext x
  simp only [transIso_apply, reflIso_add_points, rotIso_add_points,
    reflIso_rotIso, rotIso_reflIso]
  rw [show 0 - -θ / 2 + t' / 2 = Real.pi / 6 - t / 2 by linarith]
  abel

lemma paired_frame_swap {M : Set Plane} (hM : IsOrbiform M)
    {θ t t' : ℝ} {q₀ q q' : Plane} (hangle : θ + t + t' = Real.pi / 3)
    (hs : centeredFrame M (-t) q ⊆ regHex)
    (hs' : centeredFrame (reflIso 0 '' centeredFrame M θ q₀) (-t') q' ⊆ regHex) :
    centeredFrame (reflIso 0 '' centeredFrame M θ q₀) (-t') q' =
      reflIso (Real.pi / 6) '' centeredFrame M (-t) q := by
  let N := centeredFrame M (-t) q
  let N' := centeredFrame (reflIso 0 '' centeredFrame M θ q₀) (-t') q'
  let o := rotIso t' (reflIso 0 q₀) + q' - reflIso (Real.pi / 6) q
  have himg : N' = transIso o '' (reflIso (Real.pi / 6) '' N) := paired_frame_image hangle
  have hN : IsOrbiform N := centeredFrame_orbiform hM _ _
  have hN' : IsOrbiform N' :=
    centeredFrame_orbiform ((centeredFrame_orbiform hM _ _).image_isometry _) _ _
  have h0 := hAng_regHex_zero hN' hs'
  have h1 := hAng_regHex_sixty hN' hs'
  rw [himg, (hN.image_isometry _).hAng_trans, hN.hAng_refl,
    show 2 * (Real.pi / 6) - 0 = Real.pi / 3 by ring, hAng_regHex_sixty hN hs] at h0
  rw [himg, (hN.image_isometry _).hAng_trans, hN.hAng_refl,
    show 2 * (Real.pi / 6) - Real.pi / 3 = 0 by ring, hAng_regHex_zero hN hs] at h1
  have hO : o = 0 := by
    simp only [dot2, unitVec, Real.cos_zero, Real.sin_zero, Real.cos_pi_div_three,
      Real.sin_pi_div_three, one_mul, zero_mul, add_zero] at h0 h1
    have hre : o.re = 0 := by linarith
    rw [hre, mul_zero, zero_add] at h1
    have him : o.im = 0 := by
      have he : Real.sqrt 3 / 2 * o.im = 0 := by linarith
      exact (mul_eq_zero.mp he).resolve_left (by positivity)
    exact Complex.ext hre him
  change N' = reflIso (Real.pi / 6) '' N
  rw [himg, hO]
  ext x
  simp only [Set.mem_image, transIso_apply, add_zero, exists_eq_right]

lemma swap_M_R (d : ℝ) : reflIso (Real.pi / 6) (M_R d) = N_R (-d) := by
  apply Complex.ext <;>
    simp [reflIso_apply, show 2 * (Real.pi / 6) = Real.pi / 3 by ring,
      ← v_R_eq_unitVec, v_R, M_R, N_R, j_R] <;> ring

lemma swap_N_R (b : ℝ) : reflIso (Real.pi / 6) (N_R b) = M_R (-b) := by
  have he := swap_M_R (-b)
  rw [neg_neg] at he
  rw [← he]
  exact (reflIso (Real.pi / 6)).left_inv _

lemma clockwise_contact_tangent {M : Set Plane} (hM : IsOrbiform M)
    {α t : ℝ} {x y : Plane} (hx : IsAngleSupport M α x)
    (hy : IsAngleSupport M (α - t) y) (ht : 0 < t) (htπ : t < Real.pi / 2) :
    dot2 (Jvec (unitVec (α - t))) y ≤
      Real.cos t * dot2 (Jvec (unitVec α)) x + Real.sin t * hAng M α := by
  have hcmp := (angle_support_tangent_compare hM hx hy).2
  rw [show α - t - α = -t by ring, Real.cos_neg, Real.sin_neg] at hcmp
  have h := hcmp ⟨(Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], htπ⟩).le,
    neg_lt_zero.mpr (Real.sin_pos_of_pos_of_lt_pi ht (by linarith [Real.pi_pos]))⟩
  rw [dot2_tangent_turn α (α - t) x, show α - t - α = -t by ring, Real.cos_neg, Real.sin_neg,
    hx.2] at h
  linarith

lemma lift_tangential_component (θ α : ℝ) (q z : Plane) :
    dot2 (Jvec (unitVec (α + θ))) (rotIso θ z + frameOrigin θ q) =
      dot2 (Jvec (unitVec α)) z - dot2 (Jvec (unitVec α)) q := by
  rw [dot2_add_right, dot2_Jvec_unitVec_rot_both, frameOrigin, dot2_Jvec_unitVec_rot_both,
    dot2_neg_right, sub_eq_add_neg]

lemma contact_clockwise_bounds {M : Set Plane} (hM : IsOrbiform M)
    (hsub : M ⊆ regHex) {d b c D t : ℝ} {q : Plane} (h : HexContacts M d b c)
    (hd : d ≤ D) (hb : b ≤ D) (ht : 0 < t) (htπ : t < Real.pi / 2)
    (hlow : 1 / 2 ≤ 1 / 2 * Real.cos t - D * Real.sin t)
    (hhigh : 1 / 2 * Real.sin t + D * Real.cos t < 0.095)
    (hupper : hAng M (-t) - 1 / 2 ≤ 0.016)
    (hq : centeredFrame M (-t) q ⊆ regHex)
    {d' b' c' : ℝ} (h' : HexContacts (centeredFrame M (-t) q) d' b' c') :
    d' < 0.115 ∧ b' < 0.115 := by
  have htcos := (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], htπ⟩).le
  have htsin := (Real.sin_pos_of_pos_of_lt_pi ht (by linarith [Real.pi_pos])).le
  have aU := h.support_u hM hsub
  have aV := h.support_v hM hsub
  have hNU : dot2 (Jvec (unitVec 0)) (M_R d + u_R) = d := by
    rw [← u_R_eq_unitVec, dot2_add_right, dot2_Ju_M_R, dot2_Jvec_self, add_zero]
  have hNV : dot2 (Jvec (unitVec (Real.pi / 3))) (N_R b + v_R) = b := by
    rw [← v_R_eq_unitVec, dot2_add_right, dot2_Jv_N_R, dot2_Jvec_self, add_zero]
  have hNU' : dot2 (Jvec (unitVec 0)) (M_R d' + u_R) = d' := by
    rw [← u_R_eq_unitVec, dot2_add_right, dot2_Ju_M_R, dot2_Jvec_self, add_zero]
  have hNV' : dot2 (Jvec (unitVec (Real.pi / 3))) (N_R b' + v_R) = b' := by
    rw [← v_R_eq_unitVec, dot2_add_right, dot2_Jv_N_R, dot2_Jvec_self, add_zero]
  have hold (α s : ℝ) (x : Plane) (hx : IsAngleSupport M α x) (he : hAng M α = 1 / 2)
      (hx' : dot2 (Jvec (unitVec α)) x = s) (hD : s ≤ D) :
      0 ≤ hAng M (α - t) - 1 / 2 := by
    have hvec : unitVec (α - t) = Real.cos t • unitVec α - Real.sin t • Jvec (unitVec α) := by
      apply Complex.ext <;>
        simp only [Complex.sub_re, Complex.sub_im, Complex.smul_re, Complex.smul_im,
          Jvec_re, Jvec_im, unitVec_re, unitVec_im, smul_eq_mul, Real.cos_sub, Real.sin_sub] <;> ring
    have hm := hM.dot2_le_supportFn (unitVec (α - t)) hx.1
    change dot2 (unitVec (α - t)) x ≤ hAng M (α - t) at hm
    rw [hvec, dot2_sub_left, dot2_smul_left, dot2_smul_left, hx.2, he, hx'] at hm
    linarith only [hm, hlow, mul_le_mul_of_nonneg_left hD htsin]
  have hU := hAng_regHex_zero hM hsub
  have hV := hAng_regHex_sixty hM hsub
  have hsu : 0 ≤ hAng M (-t) - 1 / 2 := by
    simpa only [zero_sub] using hold 0 d _ aU hU hNU hd
  have hsv := hold (Real.pi / 3) b _ aV hV hNV hb
  let su := hAng M (-t) - 1 / 2
  let sv := hAng M (Real.pi / 3 - t) - 1 / 2
  have hqeq := frameShift_coords hM hq
  rw [← sub_eq_add_neg] at hqeq
  change q.re = -su ∧ q.im = (su - 2 * sv) / Real.sqrt 3 at hqeq
  have hqden : (0 : ℝ) < Real.sqrt 3 := by positivity
  have hqden' : (17 / 10 : ℝ) < Real.sqrt 3 := by
    nlinarith only [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), hqden]
  have hqim : q.im < 0.02 := by
    rw [hqeq.2, div_lt_iff₀ hqden]
    dsimp [su, sv]
    linarith
  have hqv : dot2 (Jvec (unitVec (Real.pi / 3))) q < 0.02 := by
    have hformula : dot2 (Jvec (unitVec (Real.pi / 3))) q = (2 * su - sv) / Real.sqrt 3 := by
      simp only [dot2, Jvec_re, Jvec_im, unitVec_re, unitVec_im, Real.cos_pi_div_three,
        Real.sin_pi_div_three, hqeq.1, hqeq.2]
      field_simp
      nlinarith only [congrArg (fun s : ℝ => su * s) (Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3))]
    rw [hformula, div_lt_iff₀ hqden]
    dsimp [su, sv]
    linarith
  have hqu : dot2 (Jvec (unitVec 0)) q < 0.02 := by
    simpa [dot2, unitVec] using hqim
  have hn := centeredFrame_orbiform hM (-t) q
  have hw (α : ℝ) (s s' : ℝ) (x z : Plane) (hx : IsAngleSupport M α x)
      (hz : IsAngleSupport (centeredFrame M (-t) q) α z)
      (he : hAng M α = 1 / 2) (hx' : dot2 (Jvec (unitVec α)) x = s)
      (hz' : dot2 (Jvec (unitVec α)) z = s') (hD : s ≤ D)
      (hqb : dot2 (Jvec (unitVec α)) q < 0.02) : s' < 0.115 := by
    have hy := hz.lift_centeredFrame hM
    rw [← sub_eq_add_neg] at hy
    have hc := clockwise_contact_tangent hM hx hy ht htπ
    rw [sub_eq_add_neg, lift_tangential_component, hz', hx', he] at hc
    linarith only [hc, hqb, hhigh, mul_le_mul_of_nonneg_left hD htcos]
  exact ⟨hw 0 d d' _ _ aU (h'.support_u hn hq) hU hNU hNU' hd hqu,
    hw (Real.pi / 3) b b' _ _ aV (h'.support_v hn hq) hV hNV hNV' hb hqv⟩

/-- The reflected pair yields a third balanced frame with two small absolute contact values. -/
lemma third_frame_contacts {M : Set Plane} (hM : IsOrbiform M) (hsub : M ⊆ regHex)
    {γ h D : ℝ} {q₀ : Plane}
    (hγ : 2 * γ < Real.pi / 6) (hh0 : 0 ≤ h) (hhγ : h < γ)
    (hplus : hexDev M (Real.pi / 6 + γ) < 0)
    (h'plus : hexDev (reflIso 0 '' centeredFrame M (Real.pi / 6 + h) q₀)
      (Real.pi / 6 + γ) < 0)
    (hsub' : reflIso 0 '' centeredFrame M (Real.pi / 6 + h) q₀ ⊆ regHex)
    {d b c d₁ b₁ c₁ : ℝ} (hC : HexContacts M d b c)
    (hC₁ : HexContacts (reflIso 0 '' centeredFrame M (Real.pi / 6 + h) q₀) d₁ b₁ c₁)
    (hd : d ≤ D) (hb : b ≤ D) (hd₁ : d₁ ≤ D) (hb₁ : b₁ ≤ D)
    (hest : ∀ t ∈ Ioo (γ - h) (Real.pi / 6 - γ),
      1 / 2 ≤ 1 / 2 * Real.cos t - D * Real.sin t ∧
      1 / 2 * Real.sin t + D * Real.cos t < 0.095)
    (hupper : ∀ t ∈ Ioo (γ - h) (Real.pi / 6 - γ), hAng M (-t) - 1 / 2 ≤ 0.016)
    (hupper' : ∀ t ∈ Ioo (γ - h) (Real.pi / 6 - γ),
      hAng (reflIso 0 '' centeredFrame M (Real.pi / 6 + h) q₀) (-t) - 1 / 2 ≤ 0.016) :
    ∃ t q, centeredFrame M (-t) q ⊆ regHex ∧
      ∃ d₂ b₂ c₂, HexContacts (centeredFrame M (-t) q) d₂ b₂ c₂ ∧
      |d₂| < 0.115 ∧ |b₂| < 0.115 := by
  let M' := reflIso 0 '' centeredFrame M (Real.pi / 6 + h) q₀
  have hM' : IsOrbiform M' := (centeredFrame_orbiform hM _ _).image_isometry _
  obtain ⟨t, t', ht, ht', hsum, hz, hz'⟩ :=
    exists_paired_balance_root hM hγ hh0 hplus h'plus
  obtain ⟨q, hq⟩ := centeredFrame_exists hM hz
  obtain ⟨q', hq'⟩ := centeredFrame_exists hM' hz'
  have himg := paired_frame_swap hM (θ := Real.pi / 6 + h) (q₀ := q₀)
    (by linarith only [hsum]) hq hq'
  let N := centeredFrame M (-t) q
  let N' := centeredFrame M' (-t') q'
  have hN : IsOrbiform N := centeredFrame_orbiform hM _ _
  have hN' : IsOrbiform N' := centeredFrame_orbiform hM' _ _
  obtain ⟨d₂, b₂, c₂, hC₂⟩ := HexContacts.exist hN hq
  obtain ⟨d₃, b₃, c₃, hC₃⟩ := HexContacts.exist hN' hq'
  have hm : M_R (-b₂) ∈ N' := by
    change M_R (-b₂) ∈ centeredFrame M' (-t') q'
    rw [himg]
    exact ⟨_, hC₂.negV, swap_N_R b₂⟩
  have hn : N_R (-d₂) ∈ N' := by
    change N_R (-d₂) ∈ centeredFrame M' (-t') q'
    rw [himg]
    exact ⟨_, hC₂.negU, swap_M_R d₂⟩
  have hC₃' := HexContacts.of_negative hN' hq' hm hn hC₃.negW
  have h0 : 0 < t := by linarith only [ht.1, hhγ]
  have h0' : 0 < t' := by linarith only [ht'.1, hhγ]
  have hπ : t < Real.pi / 2 := by linarith only [ht.2, hhγ, hh0, Real.pi_pos]
  have hπ' : t' < Real.pi / 2 := by linarith only [ht'.2, hhγ, hh0, Real.pi_pos]
  have ha := contact_clockwise_bounds hM hsub hC hd hb h0 hπ (hest t ht).1 (hest t ht).2
    (hupper t ht) hq hC₂
  have ha' := contact_clockwise_bounds hM' hsub' hC₁ hd₁ hb₁ h0' hπ'
    (hest t' ht').1 (hest t' ht').2 (hupper' t' ht') hq' hC₃'
  exact ⟨t, q, hq, d₂, b₂, c₂, hC₂, abs_lt.mpr ⟨by linarith only [ha'.2], ha.1⟩,
    abs_lt.mpr ⟨by linarith only [ha'.1], ha.2⟩⟩

end C13b.ZG
