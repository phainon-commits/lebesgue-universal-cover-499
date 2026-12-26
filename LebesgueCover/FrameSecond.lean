module

public import LebesgueCover.FrameContacts
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

@[expose] public section

open Set Real Complex

namespace C13b.ZG

lemma second_frame_origin_norm {M : Set Plane} (hM : IsOrbiform M) {θ : ℝ} {q : Plane}
    (hroot : hexDev M θ = 0) (hs : centeredFrame M θ q ⊆ regHex)
    (hB₀ : -0.0003 ≤ hAng M θ - 1 / 2)
    (hB₁ : hAng M θ - 1 / 2 < 0.012)
    (hA₀ : 0.0017 < hAng M (Real.pi / 3 + θ) - 1 / 2)
    (hF₁ : hAng M (θ + 2 * Real.pi / 3) - 1 / 2 < 0.007) :
    ‖frameOrigin θ q‖ < 0.023 := by
  let B := hAng M θ - 1 / 2
  let A := hAng M (Real.pi / 3 + θ) - 1 / 2
  let F := hAng M (θ + 2 * Real.pi / 3) - 1 / 2
  have hBAF : A = B + F := by
    unfold hexDev at hroot
    rw [add_comm θ (Real.pi / 3)] at hroot
    dsimp [A, B, F]
    linarith
  have hq := frameShift_coords hM hs
  change q.re = -B ∧ q.im = (B - 2 * A) / Real.sqrt 3 at hq
  change -0.0003 ≤ B at hB₀
  change B < 0.012 at hB₁
  change 0.0017 < A at hA₀
  change F < 0.007 at hF₁
  have hd : 0 < Real.sqrt 3 := by positivity
  have hd₁ : (17 / 10 : ℝ) < Real.sqrt 3 := by
    nlinarith only [hd, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  have hre : |q.re| < 0.012 := by
    rw [hq.1, abs_neg]
    exact abs_lt.mpr ⟨by linarith, hB₁⟩
  have him : |q.im| < 0.016 := by
    rw [hq.2, abs_div, abs_of_pos hd, div_lt_iff₀ hd]
    exact abs_lt.mpr ⟨by linarith, by linarith⟩
  rw [frameOrigin_norm]
  have hsq := Complex.sq_norm q
  rw [Complex.normSq_apply] at hsq
  have hre2 : q.re ^ 2 < (0.012 : ℝ) ^ 2 :=
    sq_lt_sq.mpr (by simpa only [abs_of_pos (by norm_num : (0 : ℝ) < 0.012)] using hre)
  have him2 : q.im ^ 2 < (0.016 : ℝ) ^ 2 :=
    sq_lt_sq.mpr (by simpa only [abs_of_pos (by norm_num : (0 : ℝ) < 0.016)] using him)
  have hb : ‖q‖ ^ 2 < (0.023 : ℝ) ^ 2 := by nlinarith only [hsq, hre2, him2]
  exact (sq_lt_sq₀ (norm_nonneg _) (by norm_num)).mp hb

lemma second_frame_v_component {M : Set Plane} (hM : IsOrbiform M)
    {h ε : ℝ} {q : Plane} (hs : centeredFrame M (Real.pi / 6 + h) q ⊆ regHex)
    (hh : 0 ≤ h) (hh' : h ≤ 0.108) (hε : 0 ≤ ε) (hε' : ε ≤ 0.00028)
    (hB : -ε ≤ hAng M (Real.pi / 6 + h) - 1 / 2)
    (hA : 0.0017 < hAng M (Real.pi / 3 + (Real.pi / 6 + h)) - 1 / 2) :
    ε < dot2 v_R (frameOrigin (Real.pi / 6 + h) q) := by
  let B := hAng M (Real.pi / 6 + h) - 1 / 2
  let A := hAng M (Real.pi / 3 + (Real.pi / 6 + h)) - 1 / 2
  have hq := frameShift_coords hM hs
  change q.re = -B ∧ q.im = (B - 2 * A) / Real.sqrt 3 at hq
  change -ε ≤ B at hB
  change 0.0017 < A at hA
  have hd : 0 < Real.sqrt 3 := by positivity
  have hdsq := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  have hd₁ : (17 / 10 : ℝ) < Real.sqrt 3 := by nlinarith only [hd, hdsq]
  have hd₂ : Real.sqrt 3 < 1.74 := by nlinarith only [hd, hdsq]
  have htcos : 0.994 ≤ Real.cos h := by
    nlinarith only [Real.one_sub_sq_div_two_le_cos (x := h),
      mul_nonneg hh (sub_nonneg.mpr hh'), hh']
  have htsin : Real.sin h ≤ 0.108 := (Real.sin_le hh).trans hh'
  have htpos : 0 ≤ Real.sin h := Real.sin_nonneg_of_nonneg_of_le_pi hh
    (by linarith only [hh', Real.two_le_pi])
  have hratio₀ : 0.57 < Real.cos h / Real.sqrt 3 := by
    rw [lt_div_iff₀ hd]
    linarith
  have hratio₁ : Real.cos h / Real.sqrt 3 < 0.59 := by
    rw [div_lt_iff₀ hd]
    linarith [Real.cos_le_one h]
  have heq : dot2 v_R (frameOrigin (Real.pi / 6 + h) q) =
      (Real.cos h / Real.sqrt 3 + Real.sin h) * B +
      (Real.cos h / Real.sqrt 3 - Real.sin h) * A := by
    rw [v_R_eq_unitVec, frameOrigin, dot2_unitVec_rotIso,
      show Real.pi / 3 - (Real.pi / 6 + h) = Real.pi / 6 - h by ring, dot2_neg_right]
    simp only [dot2, unitVec, Real.cos_sub, Real.sin_sub, Real.cos_pi_div_six,
      Real.sin_pi_div_six, hq.1, hq.2]
    field_simp
    nlinarith only [congrArg (fun x : ℝ => Real.cos h * B * x) hdsq]
  rw [heq]
  have hcB : 0 ≤ Real.cos h / Real.sqrt 3 + Real.sin h := by linarith
  have hcB' : Real.cos h / Real.sqrt 3 + Real.sin h ≤ 0.7 := by linarith
  have hcA : 0.46 < Real.cos h / Real.sqrt 3 - Real.sin h := by linarith
  have htermB : -(0.7 * ε) ≤ (Real.cos h / Real.sqrt 3 + Real.sin h) * B := by
    nlinarith only [mul_le_mul_of_nonneg_left hB hcB, mul_le_mul_of_nonneg_right hcB' hε]
  have htermA : 0.46 * 0.0017 < (Real.cos h / Real.sqrt 3 - Real.sin h) * A := by
    exact mul_lt_mul hcA hA.le (by norm_num) (by linarith)
  linarith

lemma second_frame_upper_impossible {M : Set Plane} (hsub : M ⊆ regHex)
    {h : ℝ} {q z : Plane} {k : ℤ}
    (ho : ‖frameOrigin (Real.pi / 6 + h) q‖ < 0.023)
    (hz : 0.523 < z.re * Real.sin h + z.im * Real.cos h)
    (hm : z ∈ rotIso (k * (Real.pi / 3)) '' centeredFrame M (Real.pi / 6 + h) q) :
    False := by
  let θ := Real.pi / 6 + h
  let α := (k : ℝ) * (Real.pi / 3)
  obtain ⟨y, hy, rfl⟩ := hm
  change y ∈ centeredFrame M θ q at hy
  change 0.523 < (rotIso α y).re * Real.sin h + (rotIso α y).im * Real.cos h at hz
  have hm' := centeredFrame_mem_iff.mp hy
  have hH := rotIso_k_pi_div_three_regHex k (hsub hm')
  have hn : ‖rotIso α (frameOrigin θ q)‖ < 0.023 := by
    simpa only [rotIso_apply, norm_mul, norm_unitVec, one_mul] using ho
  have hErr : -(0.023 : ℝ) < dot2 w_R (rotIso α (frameOrigin θ q)) := by
    have he := abs_dot2_le_norm_mul_norm w_R (rotIso α (frameOrigin θ q))
    rw [norm_w_R, one_mul] at he
    exact (abs_lt.mp (he.trans_lt hn)).1
  have hProj : dot2 w_R (rotIso θ (rotIso α y)) =
      (rotIso α y).re * Real.sin h + (rotIso α y).im * Real.cos h := by
    rw [w_R_eq_unitVec, dot2_unitVec_rotIso, show 2 * Real.pi / 3 - θ = Real.pi / 2 - h by
      dsimp [θ]; ring]
    simp only [dot2, unitVec, Real.cos_pi_div_two_sub, Real.sin_pi_div_two_sub]
    ring
  have hface := hH.2.2.1
  change dot2 (unitVec (2 * Real.pi / 3)) (rotIso α (rotIso θ y + frameOrigin θ q)) ≤ 1 / 2 at hface
  rw [← w_R_eq_unitVec, rotIso_add_points, dot2_add_right, rotIso_add_angle α θ,
    add_comm α θ, ← rotIso_add_angle θ α, hProj] at hface
  linarith

lemma second_frame_halfturn_lower_impossible {M : Set Plane} (hsub : M ⊆ regHex)
    {h ε : ℝ} {q z : Plane} (ho : ε < dot2 v_R (frameOrigin (Real.pi / 6 + h) q))
    (hz : 1 / 2 - ε ≤ dot2 v_R (-rotIso (Real.pi / 6 + h) z))
    (hm : z ∈ rotIso Real.pi '' centeredFrame M (Real.pi / 6 + h) q) : False := by
  obtain ⟨y, hy, rfl⟩ := hm
  rw [rotIso_angle_pi, rotIso_neg_point, neg_neg] at hz
  have hface := (hsub (centeredFrame_mem_iff.mp hy)).2.1
  rw [← v_R_eq_unitVec, dot2_add_right] at hface
  linarith

end C13b.ZG
