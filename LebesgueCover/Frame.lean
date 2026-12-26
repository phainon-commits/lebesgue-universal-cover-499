module

public import LebesgueCover.Base
public import LebesgueCover.AngleSelect

/-!
# Changes of frame and support contacts

The translations in `centeredFrame` are in the rotated coordinate system.
-/

@[expose] public section

open Set Real Complex

namespace C13b.ZG

noncomputable def centeredFrame (M : Set Plane) (θ : ℝ) (q : Plane) : Set Plane :=
  transIso q '' (rotIso (-θ) '' M)

noncomputable def frameOrigin (θ : ℝ) (q : Plane) : Plane :=
  rotIso θ (-q)

lemma rotIso_add_angle (a b : ℝ) (z : Plane) :
    rotIso a (rotIso b z) = rotIso (a + b) z := by
  simp only [rotIso_apply, ← mul_assoc, unitVec_add_mul]

lemma rotIso_add_points (a : ℝ) (x y : Plane) :
    rotIso a (x + y) = rotIso a x + rotIso a y := by
  simp [mul_add]

lemma rotIso_neg_point (a : ℝ) (x : Plane) : rotIso a (-x) = -(rotIso a x) := by
  simp

lemma rotIso_sub_points (a : ℝ) (x y : Plane) :
    rotIso a (x - y) = rotIso a x - rotIso a y := by
  simp [mul_sub]

lemma rotIso_angle_zero (x : Plane) : rotIso 0 x = x := by
  have h : unitVec 0 = 1 := by apply Complex.ext <;> simp [unitVec]
  simp [h]

lemma rotIso_angle_pi (x : Plane) : rotIso Real.pi x = -x := by
  have h : unitVec Real.pi = -1 := by apply Complex.ext <;> simp [unitVec]
  simp [h]

lemma rotIso_period_int (a : ℝ) (k : ℤ) (x : Plane) :
    rotIso (a + k * (2 * Real.pi)) x = rotIso a x := by
  have hu : unitVec (a + k * (2 * Real.pi)) = unitVec a := by
    apply Complex.ext <;> simp [unitVec, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]
  simp only [rotIso_apply, hu]

lemma reflIso_add_points (a : ℝ) (x y : Plane) :
    reflIso a (x + y) = reflIso a x + reflIso a y := by
  simp [mul_add]

lemma reflIso_rotIso (a b : ℝ) (x : Plane) :
    reflIso a (rotIso b x) = reflIso (a - b / 2) x := by
  have h : starRingEnd ℂ (unitVec b) = unitVec (-b) := by
    apply Complex.ext <;> simp [unitVec, Real.cos_neg, Real.sin_neg]
  simp only [rotIso_apply, reflIso_apply, map_mul, h, ← mul_assoc, unitVec_add_mul]
  congr 2
  ring

lemma rotIso_reflIso (a b : ℝ) (x : Plane) :
    rotIso a (reflIso b x) = reflIso (b + a / 2) x := by
  simp only [rotIso_apply, reflIso_apply, ← mul_assoc, unitVec_add_mul]
  congr 2
  ring

lemma rot_four_lower_reflect (M : Set Plane) :
    reflIso (2 * Real.pi / 3) '' (rotIso (4 * (Real.pi / 3)) '' M) = reflIso 0 '' M := by
  rw [Set.image_image]
  apply congrArg (fun f : Plane → Plane => f '' M)
  funext x
  rw [reflIso_rotIso, show 2 * Real.pi / 3 - (4 * (Real.pi / 3)) / 2 = 0 by ring]

lemma dot2_unitVec_rot_both (α θ : ℝ) (z : Plane) :
    dot2 (unitVec (α + θ)) (rotIso θ z) = dot2 (unitVec α) z := by
  rw [dot2_unitVec_rotIso, add_sub_cancel_right]

lemma Jvec_unitVec (α : ℝ) : Jvec (unitVec α) = unitVec (α + Real.pi / 2) := by
  apply Complex.ext <;> simp [unitVec, Real.cos_add, Real.sin_add]

lemma Jvec_neg (x : Plane) : Jvec (-x) = -Jvec x := by
  apply Complex.ext <;> simp [Jvec]

lemma dot2_Jvec_unitVec_rot_both (α θ : ℝ) (z : Plane) :
    dot2 (Jvec (unitVec (α + θ))) (rotIso θ z) = dot2 (Jvec (unitVec α)) z := by
  simp only [Jvec_unitVec, dot2_unitVec_rotIso]
  congr 2
  ring

lemma centeredFrame_orbiform {M : Set Plane} (hM : IsOrbiform M) (θ : ℝ) (q : Plane) :
    IsOrbiform (centeredFrame M θ q) :=
  (hM.image_isometry (rotIso (-θ))).image_isometry (transIso q)

lemma centeredFrame_exists {M : Set Plane} (hM : IsOrbiform M) {θ : ℝ}
    (hz : hexDev M θ = 0) : ∃ q : Plane, centeredFrame M θ q ⊆ regHex := by
  have hd : hexDiscrepancy M (-θ) = 0 := by rwa [← hexDev_eq_hexDiscrepancy, neg_neg]
  obtain ⟨q, hq, _, _⟩ := hM.inscribed_regHex_of_discrepancy_zero hd
  exact ⟨q, hq⟩

lemma centeredFrame_mem_iff {M : Set Plane} {θ : ℝ} {q z : Plane} :
    z ∈ centeredFrame M θ q ↔ rotIso θ z + frameOrigin θ q ∈ M := by
  have h_inv (x : Plane) : rotIso θ (rotIso (-θ) x) = x := by
    rw [rotIso_add_angle, add_neg_cancel, rotIso_angle_zero]
  have h_inv' (x : Plane) : rotIso (-θ) (rotIso θ x) = x := by
    rw [rotIso_add_angle, neg_add_cancel, rotIso_angle_zero]
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    simpa only [transIso_apply, rotIso_add_points, frameOrigin, rotIso_neg_point, h_inv,
      add_neg_cancel_right] using hx
  · intro hx
    refine ⟨rotIso (-θ) (rotIso θ z + frameOrigin θ q), ⟨_, hx, rfl⟩, ?_⟩
    simp only [transIso_apply, rotIso_add_points, frameOrigin, h_inv', neg_add_cancel_right]

lemma centeredFrame_hAng {M : Set Plane} (hM : IsOrbiform M) (θ α : ℝ) (q : Plane) :
    hAng (centeredFrame M θ q) α = hAng M (α + θ) + dot2 (unitVec α) q := by
  simp only [centeredFrame, (hM.image_isometry _).hAng_trans, hM.hAng_rot, sub_neg_eq_add]

lemma centeredFrame_hexDev {M : Set Plane} (hM : IsOrbiform M) (θ α : ℝ) (q : Plane) :
    hexDev (centeredFrame M θ q) α = hexDev M (α + θ) := by
  rw [centeredFrame, IsOrbiform.hexDev_trans (hM.image_isometry (rotIso (-θ))),
    IsOrbiform.hexDev_rot hM, sub_neg_eq_add]

lemma hAng_half_of_faces {M : Set Plane} (hM : IsOrbiform M) (α : ℝ)
    (hp : ∀ x ∈ M, dot2 (unitVec α) x ≤ 1 / 2)
    (hm : ∀ x ∈ M, dot2 (-unitVec α) x ≤ 1 / 2) : hAng M α = 1 / 2 := by
  have ha := (hM.supportFn_le_iff _ _).mpr hp
  have hb := (hM.supportFn_le_iff _ _).mpr hm
  have hc := hM.constant_width (norm_unitVec α)
  unfold hAng
  linarith

lemma hAng_regHex_zero {M : Set Plane} (hM : IsOrbiform M) (hsub : M ⊆ regHex) :
    hAng M 0 = 1 / 2 := by
  refine hAng_half_of_faces hM 0 (fun x hx => (hsub hx).1) (fun x hx => ?_)
  simpa only [← unitVec_add_pi, zero_add] using (hsub hx).2.2.2.1

lemma hAng_regHex_sixty {M : Set Plane} (hM : IsOrbiform M) (hsub : M ⊆ regHex) :
    hAng M (Real.pi / 3) = 1 / 2 := by
  refine hAng_half_of_faces hM _ (fun x hx => (hsub hx).2.1) (fun x hx => ?_)
  simpa only [← v_R_eq_unitVec, neg_v_R_eq_unitVec] using (hsub hx).2.2.2.2.1

lemma hAng_regHex_onetwenty {M : Set Plane} (hM : IsOrbiform M) (hsub : M ⊆ regHex) :
    hAng M (2 * Real.pi / 3) = 1 / 2 := by
  refine hAng_half_of_faces hM _ (fun x hx => (hsub hx).2.2.1) (fun x hx => ?_)
  simpa only [← w_R_eq_unitVec, neg_w_R_eq_unitVec] using (hsub hx).2.2.2.2.2

lemma frameOrigin_normal {M : Set Plane} (hM : IsOrbiform M) {θ α : ℝ} {q : Plane}
    (hs : hAng (centeredFrame M θ q) α = 1 / 2) :
    dot2 (unitVec (α + θ)) (frameOrigin θ q) = hAng M (α + θ) - 1 / 2 := by
  rw [centeredFrame_hAng hM] at hs
  rw [frameOrigin, dot2_unitVec_rot_both, dot2_neg_right]
  linarith

lemma frameOrigin_norm (θ : ℝ) (q : Plane) : ‖frameOrigin θ q‖ = ‖q‖ := by
  rw [frameOrigin, rotIso_apply, norm_mul, norm_unitVec, one_mul, norm_neg]

lemma frameShift_coords {M : Set Plane} (hM : IsOrbiform M) {θ : ℝ} {q : Plane}
    (hs : centeredFrame M θ q ⊆ regHex) :
    q.re = -(hAng M θ - 1 / 2) ∧
      q.im = (hAng M θ - 1 / 2 - 2 * (hAng M (Real.pi / 3 + θ) - 1 / 2)) /
        Real.sqrt 3 := by
  have h0 := hAng_regHex_zero (centeredFrame_orbiform hM θ q) hs
  have h1 := hAng_regHex_sixty (centeredFrame_orbiform hM θ q) hs
  rw [centeredFrame_hAng hM θ 0 q, zero_add] at h0
  rw [centeredFrame_hAng hM] at h1
  simp only [dot2, unitVec, Real.cos_zero, Real.sin_zero, one_mul, zero_mul, add_zero] at h0
  simp only [dot2, unitVec, Real.cos_pi_div_three, Real.sin_pi_div_three] at h1
  exact ⟨by linarith, (eq_div_iff (Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 3))).mpr
    (by linarith)⟩

/-- In an angular frame, being a support point is expressed by attaining the support value. -/
def IsAngleSupport (M : Set Plane) (α : ℝ) (x : Plane) : Prop :=
  x ∈ M ∧ dot2 (unitVec α) x = hAng M α

lemma IsAngleSupport.sub_normal {M : Set Plane} (hM : IsOrbiform M) {α : ℝ} {x : Plane}
    (hx : IsAngleSupport M α x) : x - unitVec α ∈ M := by
  refine hM.sub_unit_mem_of_support (norm_unitVec α) hx.1 (fun y hy => ?_)
  rw [hx.2]
  exact hM.dot2_le_supportFn _ hy

lemma IsAngleSupport.antipodal {M : Set Plane} (hM : IsOrbiform M) {α : ℝ} {x : Plane}
    (hx : IsAngleSupport M α x) :
    IsAngleSupport M (α + Real.pi) (x - unitVec α) := by
  refine ⟨hx.sub_normal hM, ?_⟩
  rw [unitVec_add_pi, dot2_neg_left, dot2_sub_right, hx.2, dot2_self, norm_unitVec]
  linarith only [hM.hAng_add_pi α]

lemma dot2_antipodal_tangent (α : ℝ) (x : Plane) :
    dot2 (Jvec (unitVec (α + Real.pi))) (x - unitVec α) = -dot2 (Jvec (unitVec α)) x := by
  rw [unitVec_add_pi, Jvec_neg, dot2_neg_left, dot2_sub_right, dot2_Jvec_self, sub_zero]

lemma IsAngleSupport.unique {M : Set Plane} (hM : IsOrbiform M) {α : ℝ} {x y : Plane}
    (hx : IsAngleSupport M α x) (hy : IsAngleSupport M α y) : x = y := by
  have hdist := norm_sub_le_one hM hx.1 (hy.sub_normal hM)
  rw [show x - (y - unitVec α) = (x - y) + unitVec α by abel] at hdist
  have hsq : ‖x - y + unitVec α‖ ^ 2 ≤ (1 : ℝ) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hdist 2
  have horth : dot2 (x - y) (unitVec α) = 0 := by
    rw [dot2_comm (x - y), dot2_sub_right, hx.2, hy.2, sub_self]
  rw [norm_add_sq_dot2, norm_unitVec, horth] at hsq
  have hn : ‖x - y‖ = 0 := by nlinarith [norm_nonneg (x - y)]
  exact sub_eq_zero.mp (norm_eq_zero.mp hn)

lemma IsAngleSupport.lift_centeredFrame {M : Set Plane} (hM : IsOrbiform M)
    {θ α : ℝ} {q z : Plane} (hz : IsAngleSupport (centeredFrame M θ q) α z) :
    IsAngleSupport M (α + θ) (rotIso θ z + frameOrigin θ q) := by
  refine ⟨centeredFrame_mem_iff.mp hz.1, ?_⟩
  have heq := hz.2
  rw [centeredFrame_hAng hM] at heq
  rw [dot2_add_right, dot2_unitVec_rot_both, frameOrigin, dot2_unitVec_rot_both,
    dot2_neg_right, heq]
  ring

lemma angle_support_tangent_compare {M : Set Plane} (hM : IsOrbiform M)
    {α β : ℝ} {x y : Plane} (hx : IsAngleSupport M α x) (hy : IsAngleSupport M β y) :
    (0 ≤ Real.cos (β - α) ∧ 0 < Real.sin (β - α) →
      dot2 (Jvec (unitVec β)) x ≤ dot2 (Jvec (unitVec β)) y) ∧
    (0 ≤ Real.cos (β - α) ∧ Real.sin (β - α) < 0 →
      dot2 (Jvec (unitVec β)) y ≤ dot2 (Jvec (unitVec β)) x) := by
  have hvec : unitVec α =
      Real.cos (β - α) • unitVec β - Real.sin (β - α) • Jvec (unitVec β) := by
    have heq : α = β - (β - α) := by ring
    apply Complex.ext
    · simp only [Complex.sub_re, Complex.smul_re, Jvec_re, unitVec_re, unitVec_im, smul_eq_mul]
      conv_lhs => rw [heq, Real.cos_sub]
      ring
    · simp only [Complex.sub_im, Complex.smul_im, Jvec_im, unitVec_re, unitVec_im, smul_eq_mul]
      conv_lhs => rw [heq, Real.sin_sub]
      ring
  have hα : dot2 (unitVec α) (y - x) ≤ 0 := by
    rw [dot2_sub_right, hx.2]
    exact sub_nonpos.mpr (hM.dot2_le_supportFn _ hy.1)
  have hβ : 0 ≤ dot2 (unitVec β) (y - x) := by
    rw [dot2_sub_right, hy.2]
    exact sub_nonneg.mpr (hM.dot2_le_supportFn _ hx.1)
  rw [hvec, dot2_sub_left, dot2_smul_left, dot2_smul_left, dot2_sub_right
    (Jvec (unitVec β))] at hα
  constructor
  · rintro ⟨hc, hs⟩
    by_contra! ht
    nlinarith only [hα, mul_nonneg hc hβ, mul_neg_of_pos_of_neg hs (sub_neg.mpr ht)]
  · rintro ⟨hc, hs⟩
    by_contra! ht
    nlinarith only [hα, mul_nonneg hc hβ, mul_neg_of_neg_of_pos hs (sub_pos.mpr ht)]

lemma dot2_tangent_turn (α β : ℝ) (x : Plane) :
    dot2 (Jvec (unitVec β)) x = Real.cos (β - α) * dot2 (Jvec (unitVec α)) x -
      Real.sin (β - α) * dot2 (unitVec α) x := by
  have heq : β = α + (β - α) := by ring
  simp only [dot2, Jvec_re, Jvec_im, unitVec_re, unitVec_im]
  conv_lhs => rw [heq, Real.sin_add, Real.cos_add]
  ring

lemma angle_support_ccw_tangent_lower {M : Set Plane} (hM : IsOrbiform M)
    {α β ρ R : ℝ} {x y : Plane} (hx : IsAngleSupport M α x) (hy : IsAngleSupport M β y)
    (hc : 0 ≤ Real.cos (β - α)) (hs : 0 ≤ Real.sin (β - α))
    (hsmall : Real.sin (β - α) ≤ ρ) (hR : 0 ≤ R)
    (hxnorm : ‖x‖ ≤ R) (hxt : 0 ≤ dot2 (Jvec (unitVec α)) x)
    (hzero : Real.sin (β - α) = 0 → β = α) :
    -(ρ * R) ≤ dot2 (Jvec (unitVec β)) y := by
  have hcmp : dot2 (Jvec (unitVec β)) x ≤ dot2 (Jvec (unitVec β)) y := by
    rcases hs.eq_or_lt with he | hp
    · have hb := hzero he.symm
      subst β
      rw [hx.unique hM hy]
    · exact (angle_support_tangent_compare hM hx hy).1 ⟨hc, hp⟩
  have hxn := (dot2_le_norm_of_unit (norm_unitVec α) x).trans hxnorm
  rw [dot2_tangent_turn α β x] at hcmp
  linarith only [hcmp, mul_nonneg hc hxt, mul_le_mul_of_nonneg_left hxn hs,
    mul_le_mul_of_nonneg_right hsmall hR]

lemma angle_support_cw_neg_tangent_lower {M : Set Plane} (hM : IsOrbiform M)
    {α β ρ R : ℝ} {x y : Plane} (hx : IsAngleSupport M α x) (hy : IsAngleSupport M β y)
    (hc : 0 ≤ Real.cos (β - α)) (hs : Real.sin (β - α) ≤ 0)
    (hsmall : -Real.sin (β - α) ≤ ρ) (hR : 0 ≤ R)
    (hxnorm : ‖x‖ ≤ R) (hxt : 0 ≤ -dot2 (Jvec (unitVec α)) x)
    (hzero : Real.sin (β - α) = 0 → β = α) :
    -(ρ * R) ≤ -dot2 (Jvec (unitVec β)) y := by
  have hcmp : dot2 (Jvec (unitVec β)) y ≤ dot2 (Jvec (unitVec β)) x := by
    rcases hs.eq_or_lt with he | hn
    · have hb := hzero he
      subst β
      rw [hx.unique hM hy]
    · exact (angle_support_tangent_compare hM hx hy).2 ⟨hc, hn⟩
  have hxn := (dot2_le_norm_of_unit (norm_unitVec α) x).trans hxnorm
  rw [dot2_tangent_turn α β x] at hcmp
  linarith only [hcmp, mul_nonneg hc hxt, mul_le_mul_of_nonneg_left hxn (neg_nonneg.mpr hs),
    mul_le_mul_of_nonneg_right hsmall hR]

end C13b.ZG
