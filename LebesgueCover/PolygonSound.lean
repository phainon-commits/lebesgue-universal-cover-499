/-
Copyright (c) 2026 G. Du.
Licensed under the Apache License, Version 2.0.
Adapted from upper-bound-lean in the local upstream source at work/du.
This adaptation retains the polygon certificate and uses the 499-edge area target.
-/

module

public import LebesgueCover.CertCore
public import LebesgueCover.IntervalSound
public import LebesgueCover.Defs


@[expose] public section

open Real Complex MeasureTheory
open scoped ENNReal

namespace C13b


lemma getLastD_cons_eq {α : Type} (a : α) (l : List α) :
    (a :: l).getLastD a = (a :: l)[(a :: l).length - 1]'(by simp) := by
  induction l generalizing a with
  | nil => simp
  | cons b tl ih =>
    have h1 : (a :: b :: tl).getLastD a = (b :: tl).getLastD b := by
      simp [List.getLastD]
    rw [h1, ih b]
    simp


noncomputable def planeVec (p : ExactPlane) : Plane :=
  ⟨(p.1 : ℝ) / (ONE : ℝ), (p.2.1 : ℝ) / (ONE : ℝ)⟩

noncomputable def planeOff (p : ExactPlane) : ℝ :=
  (p.2.2 : ℝ) / (ONE : ℝ)

def exactPlaneSet (p : ExactPlane) : Set Plane :=
  { z : Plane | dot2 (planeVec p) z ≤ planeOff p }

def exactPolySet (planes : List ExactPlane) : Set Plane :=
  { z : Plane | ∀ p ∈ planes, z ∈ exactPlaneSet p }

lemma planeVec_inVec2 (p : ExactPlane) :
    inVec2 (planeVec p) ((p.1, p.1), (p.2.1, p.2.1)) :=
  ⟨⟨le_rfl, le_rfl⟩, ⟨le_rfl, le_rfl⟩⟩

lemma convex_exactPlaneSet (p : ExactPlane) : Convex ℝ (exactPlaneSet p) := by
  intro x hx y hy a b ha hb hab
  change dot2 (planeVec p) (a • x + b • y) ≤ planeOff p
  rw [dot2_add_right, dot2_smul_right, dot2_smul_right]
  have h1 : a * dot2 (planeVec p) x ≤ a * planeOff p := mul_le_mul_of_nonneg_left hx ha
  have h2 : b * dot2 (planeVec p) y ≤ b * planeOff p := mul_le_mul_of_nonneg_left hy hb
  have h3 : (a + b) * planeOff p = planeOff p := by rw [hab, one_mul]
  linarith only [h1, h2, h3]

lemma convex_exactPolySet (planes : List ExactPlane) : Convex ℝ (exactPolySet planes) := by
  intro x hx y hy a b ha hb hab p hp
  exact convex_exactPlaneSet p (hx p hp) (hy p hp) ha hb hab

lemma checkExactArcPlane_sound {p : ExactPlane} {ctr : Vec2Iv} {c z : Plane}
    (hc : inVec2 c ctr) (hchk : checkExactArcPlane p ctr = true) (hz : ‖z - c‖ ≤ 1) :
    z ∈ exactPlaneSet p := by
  have hO := one_pos_R
  have hO2 : 0 < (ONE : ℝ) * (ONE : ℝ) := mul_pos hO hO
  set nx := p.1; set ny := p.2.1; set d := p.2.2
  have hsq_le : ‖planeVec p‖ ^ 2 ≤ ((divCeil (nx * nx + ny * ny) : Int) : ℝ) / (ONE : ℝ) := by
    have hnorm : ‖planeVec p‖ ^ 2 = ((nx * nx + ny * ny : Int) : ℝ) / ((ONE : ℝ) * (ONE : ℝ)) := by
      rw [Complex.sq_norm, Complex.normSq_apply]; unfold planeVec; dsimp only; push_cast; ring
    rw [hnorm, div_le_div_iff₀ hO2 hO]
    nlinarith only [le_divCeil (nx * nx + ny * ny), hO]
  have hnorm_in : inIv (‖planeVec p‖ ^ 2) (0, divCeil (nx * nx + ny * ny)) :=
    ⟨by simp, hsq_le⟩
  have hrt := inIv_sqrt hnorm_in (by decide : (0 : Int) ≥ 0)
  rw [Real.sqrt_sq (norm_nonneg _)] at hrt
  have hdot_c := inIv_v2Dot (planeVec_inVec2 p) hc
  have hle_int : (v2Dot ((nx, nx), (ny, ny)) ctr).2 +
      (ivSqrt (0, divCeil (nx * nx + ny * ny))).2 ≤ d := by
    unfold checkExactArcPlane at hchk
    simpa [nx, ny, d] using hchk
  have hle_R : (((v2Dot ((nx, nx), (ny, ny)) ctr).2 : ℝ) +
      ((ivSqrt (0, divCeil (nx * nx + ny * ny))).2 : ℝ)) / (ONE : ℝ) ≤ (d : ℝ) / (ONE : ℝ) := by
    rw [div_le_div_iff_of_pos_right hO]
    exact_mod_cast hle_int
  have hcs : dot2 (planeVec p) (z - c) ≤ ‖planeVec p‖ := by
    calc dot2 (planeVec p) (z - c) ≤ ‖planeVec p‖ * ‖z - c‖ := dot2_le_norm_mul_norm _ _
      _ ≤ ‖planeVec p‖ * 1 := mul_le_mul_of_nonneg_left hz (norm_nonneg _)
      _ = ‖planeVec p‖ := mul_one _
  have hsplit : dot2 (planeVec p) z = dot2 (planeVec p) c + dot2 (planeVec p) (z - c) := by
    rw [← dot2_add_right, add_sub_cancel]
  change dot2 (planeVec p) z ≤ (d : ℝ) / (ONE : ℝ)
  rw [add_div] at hle_R
  linarith only [hsplit, hcs, hdot_c.2, hrt.2, hle_R]

lemma checkExactHalfPlane_sound {p : ExactPlane} {nIv : Vec2Iv} {dIv : Iv}
    {n z : Plane} {d : ℝ}
    (hn : inVec2 n nIv) (hd : inIv d dIv) (hchk : checkExactHalfPlane p nIv dIv = true)
    (hzx : |z.re| ≤ 1 / 2) (hzy : |z.im| ≤ 3 / 5) (hdot : dot2 n z ≤ d) :
    z ∈ exactPlaneSet p := by
  have hO := one_pos_R
  unfold checkExactHalfPlane at hchk
  dsimp only at hchk
  set ex := if p.1 - nIv.1.1 ≥ nIv.1.2 - p.1 then p.1 - nIv.1.1 else nIv.1.2 - p.1
  set ey := if p.2.1 - nIv.2.1 ≥ nIv.2.2 - p.2.1 then p.2.1 - nIv.2.1 else nIv.2.2 - p.2.1
  have hparts : (ex ≥ 0 ∧ ey ≥ 0) ∧ dIv.2 + ((ex * 5 + ey * 6) / 10 + 2) ≤ p.2.2 := by
    simpa [ex, ey] using hchk
  have hdx : |(p.1 : ℝ) / (ONE : ℝ) - n.re| ≤ (ex : ℝ) / (ONE : ℝ) := by
    have h1 : (p.1 - nIv.1.1 : Int) ≤ ex := by dsimp only [ex]; split_ifs <;> omega
    have h2 : (nIv.1.2 - p.1 : Int) ≤ ex := by dsimp only [ex]; split_ifs <;> omega
    have h1R : ((p.1 : ℝ) - (nIv.1.1 : ℝ)) / (ONE : ℝ) ≤ (ex : ℝ) / (ONE : ℝ) := by
      rw [div_le_div_iff_of_pos_right hO]; exact_mod_cast h1
    have h2R : ((nIv.1.2 : ℝ) - (p.1 : ℝ)) / (ONE : ℝ) ≤ (ex : ℝ) / (ONE : ℝ) := by
      rw [div_le_div_iff_of_pos_right hO]; exact_mod_cast h2
    rw [sub_div] at h1R h2R
    rw [abs_le]; constructor <;> linarith only [hn.1.1, hn.1.2, h1R, h2R]
  have hdy : |(p.2.1 : ℝ) / (ONE : ℝ) - n.im| ≤ (ey : ℝ) / (ONE : ℝ) := by
    have h1 : (p.2.1 - nIv.2.1 : Int) ≤ ey := by dsimp only [ey]; split_ifs <;> omega
    have h2 : (nIv.2.2 - p.2.1 : Int) ≤ ey := by dsimp only [ey]; split_ifs <;> omega
    have h1R : ((p.2.1 : ℝ) - (nIv.2.1 : ℝ)) / (ONE : ℝ) ≤ (ey : ℝ) / (ONE : ℝ) := by
      rw [div_le_div_iff_of_pos_right hO]; exact_mod_cast h1
    have h2R : ((nIv.2.2 : ℝ) - (p.2.1 : ℝ)) / (ONE : ℝ) ≤ (ey : ℝ) / (ONE : ℝ) := by
      rw [div_le_div_iff_of_pos_right hO]; exact_mod_cast h2
    rw [sub_div] at h1R h2R
    rw [abs_le]; constructor <;> linarith only [hn.2.1, hn.2.2, h1R, h2R]
  have hdiff : dot2 (planeVec p) z - dot2 n z ≤
      ((ex : ℝ) / (ONE : ℝ)) * (1 / 2) + ((ey : ℝ) / (ONE : ℝ)) * (3 / 5) := by
    have hsub : dot2 (planeVec p) z - dot2 n z =
        ((p.1 : ℝ) / (ONE : ℝ) - n.re) * z.re + ((p.2.1 : ℝ) / (ONE : ℝ) - n.im) * z.im := by
      unfold dot2 planeVec; dsimp only; ring
    have hx_le : ((p.1 : ℝ) / (ONE : ℝ) - n.re) * z.re ≤ ((ex : ℝ) / (ONE : ℝ)) * (1 / 2) := by
      calc ((p.1 : ℝ) / (ONE : ℝ) - n.re) * z.re
          ≤ |((p.1 : ℝ) / (ONE : ℝ) - n.re) * z.re| := le_abs_self _
        _ = |(p.1 : ℝ) / (ONE : ℝ) - n.re| * |z.re| := abs_mul _ _
        _ ≤ ((ex : ℝ) / (ONE : ℝ)) * (1 / 2) :=
            mul_le_mul hdx hzx (abs_nonneg _) (div_nonneg (by exact_mod_cast hparts.1.1) hO.le)
    have hy_le : ((p.2.1 : ℝ) / (ONE : ℝ) - n.im) * z.im ≤ ((ey : ℝ) / (ONE : ℝ)) * (3 / 5) := by
      calc ((p.2.1 : ℝ) / (ONE : ℝ) - n.im) * z.im
          ≤ |((p.2.1 : ℝ) / (ONE : ℝ) - n.im) * z.im| := le_abs_self _
        _ = |(p.2.1 : ℝ) / (ONE : ℝ) - n.im| * |z.im| := abs_mul _ _
        _ ≤ ((ey : ℝ) / (ONE : ℝ)) * (3 / 5) :=
            mul_le_mul hdy hzy (abs_nonneg _) (div_nonneg (by exact_mod_cast hparts.1.2) hO.le)
    linarith only [hsub, hx_le, hy_le]
  have hpad_int : ex * 5 + ey * 6 ≤ 10 * ((ex * 5 + ey * 6) / 10 + 2) := by omega
  have hpad_R : ((ex : ℝ) / (ONE : ℝ)) * (1 / 2) + ((ey : ℝ) / (ONE : ℝ)) * (3 / 5) ≤
      (((ex * 5 + ey * 6) / 10 + 2 : Int) : ℝ) / (ONE : ℝ) := by
    have h1 : ((ex : ℝ) * 5 + (ey : ℝ) * 6) ≤ 10 * (((ex * 5 + ey * 6) / 10 + 2 : Int) : ℝ) := by
      exact_mod_cast hpad_int
    have h2 : ((ex : ℝ) / (ONE : ℝ)) * (1 / 2) + ((ey : ℝ) / (ONE : ℝ)) * (3 / 5) =
        ((ex : ℝ) * 5 + (ey : ℝ) * 6) / (10 * (ONE : ℝ)) := by ring
    rw [h2, div_le_div_iff₀ (by positivity) hO]
    nlinarith only [h1, hO]
  have hfin : (dIv.2 : ℝ) / (ONE : ℝ) + (((ex * 5 + ey * 6) / 10 + 2 : Int) : ℝ) / (ONE : ℝ) ≤
      (p.2.2 : ℝ) / (ONE : ℝ) := by
    rw [← add_div, div_le_div_iff_of_pos_right hO]
    exact_mod_cast hparts.2
  change dot2 (planeVec p) z ≤ (p.2.2 : ℝ) / (ONE : ℝ)
  linarith only [hdiff, hpad_R, hfin, hdot, hd.2]


noncomputable def exactVertReal (p1 p2 : ExactPlane) : Plane :=
  let v := exactVertNum p1 p2
  ⟨(v.1 : ℝ) / (v.2.2 : ℝ), (v.2.1 : ℝ) / (v.2.2 : ℝ)⟩

lemma exactVertReal_dot_left {p1 p2 : ExactPlane} (hdet : (exactVertNum p1 p2).2.2 ≠ 0) :
    dot2 (planeVec p1) (exactVertReal p1 p2) = planeOff p1 := by
  have hdetR : ((p1.1 : ℝ) * (p2.2.1 : ℝ) - (p1.2.1 : ℝ) * (p2.1 : ℝ)) ≠ 0 := by
    have h : ((exactVertNum p1 p2).2.2 : ℝ) ≠ 0 := by exact_mod_cast hdet
    unfold exactVertNum at h; dsimp only at h; push_cast at h; exact h
  have hO : (ONE : ℝ) ≠ 0 := one_pos_R.ne'
  unfold dot2 planeVec planeOff exactVertReal exactVertNum
  dsimp only; push_cast
  have hmul : ((p1.1 : ℝ) / (ONE : ℝ)) * (((p1.2.2 : ℝ) * (p2.2.1 : ℝ) - (p2.2.2 : ℝ) * (p1.2.1 : ℝ)) /
        ((p1.1 : ℝ) * (p2.2.1 : ℝ) - (p1.2.1 : ℝ) * (p2.1 : ℝ))) +
      ((p1.2.1 : ℝ) / (ONE : ℝ)) * (((p1.1 : ℝ) * (p2.2.2 : ℝ) - (p2.1 : ℝ) * (p1.2.2 : ℝ)) /
        ((p1.1 : ℝ) * (p2.2.1 : ℝ) - (p1.2.1 : ℝ) * (p2.1 : ℝ))) =
      (((p1.1 : ℝ) * (p2.2.1 : ℝ) - (p1.2.1 : ℝ) * (p2.1 : ℝ)) * (p1.2.2 : ℝ)) /
        ((ONE : ℝ) * ((p1.1 : ℝ) * (p2.2.1 : ℝ) - (p1.2.1 : ℝ) * (p2.1 : ℝ))) := by
    field_simp [hdetR, hO]; ring
  rw [hmul]; field_simp [hdetR, hO]

lemma exactVertReal_dot_right {p1 p2 : ExactPlane} (hdet : (exactVertNum p1 p2).2.2 ≠ 0) :
    dot2 (planeVec p2) (exactVertReal p1 p2) = planeOff p2 := by
  have hdetR : ((p1.1 : ℝ) * (p2.2.1 : ℝ) - (p1.2.1 : ℝ) * (p2.1 : ℝ)) ≠ 0 := by
    have h : ((exactVertNum p1 p2).2.2 : ℝ) ≠ 0 := by exact_mod_cast hdet
    unfold exactVertNum at h; dsimp only at h; push_cast at h; exact h
  have hO : (ONE : ℝ) ≠ 0 := one_pos_R.ne'
  unfold dot2 planeVec planeOff exactVertReal exactVertNum
  dsimp only; push_cast
  have hmul : ((p2.1 : ℝ) / (ONE : ℝ)) * (((p1.2.2 : ℝ) * (p2.2.1 : ℝ) - (p2.2.2 : ℝ) * (p1.2.1 : ℝ)) /
        ((p1.1 : ℝ) * (p2.2.1 : ℝ) - (p1.2.1 : ℝ) * (p2.1 : ℝ))) +
      ((p2.2.1 : ℝ) / (ONE : ℝ)) * (((p1.1 : ℝ) * (p2.2.2 : ℝ) - (p2.1 : ℝ) * (p1.2.2 : ℝ)) /
        ((p1.1 : ℝ) * (p2.2.1 : ℝ) - (p1.2.1 : ℝ) * (p2.1 : ℝ))) =
      (((p1.1 : ℝ) * (p2.2.1 : ℝ) - (p1.2.1 : ℝ) * (p2.1 : ℝ)) * (p2.2.2 : ℝ)) /
        ((ONE : ℝ) * ((p1.1 : ℝ) * (p2.2.1 : ℝ) - (p1.2.1 : ℝ) * (p2.1 : ℝ))) := by
    field_simp [hdetR, hO]; ring
  rw [hmul]; field_simp [hdetR, hO]


lemma cross2_exactVertReal {p0 p1 p2 : ExactPlane}
    (hd1 : 0 < (exactVertNum p0 p1).2.2) (hd2 : 0 < (exactVertNum p1 p2).2.2) :
    let v1 := exactVertNum p0 p1
    let v2 := exactVertNum p1 p2
    cross2 (exactVertReal p0 p1) (exactVertReal p1 p2) =
      ((v1.1 * v2.2.1 - v1.2.1 * v2.1 : Int) : ℝ) / ((v1.2.2 * v2.2.2 : Int) : ℝ) := by
  have h1 : ((exactVertNum p0 p1).2.2 : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hd1)
  have h2 : ((exactVertNum p1 p2).2.2 : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hd2)
  unfold cross2 exactVertReal; dsimp only; push_cast; field_simp [h1, h2]

lemma span_of_three_pos_cross {a b c : Plane}
    (hab : 0 < cross2 a b) (hbc : 0 < cross2 b c) (hca : 0 < cross2 c a) (p : Plane) :
    (0 ≤ cross2 a p ∨ 0 ≤ cross2 b p ∨ 0 ≤ cross2 c p) ∧
    (cross2 a p ≤ 0 ∨ cross2 b p ≤ 0 ∨ cross2 c p ≤ 0) := by
  have hid : cross2 b c * cross2 a p + cross2 c a * cross2 b p + cross2 a b * cross2 c p = 0 := by
    unfold cross2; ring
  constructor
  · by_contra h; push Not at h
    have h1 : cross2 b c * cross2 a p < 0 := mul_neg_of_pos_of_neg hbc h.1
    have h2 : cross2 c a * cross2 b p < 0 := mul_neg_of_pos_of_neg hca h.2.1
    have h3 : cross2 a b * cross2 c p < 0 := mul_neg_of_pos_of_neg hab h.2.2
    linarith only [hid, h1, h2, h3]
  · by_contra h; push Not at h
    have h1 : 0 < cross2 b c * cross2 a p := mul_pos hbc h.1
    have h2 : 0 < cross2 c a * cross2 b p := mul_pos hca h.2.1
    have h3 : 0 < cross2 a b * cross2 c p := mul_pos hab h.2.2
    linarith only [hid, h1, h2, h3]

private lemma checkKPolyArea_buildVerts_length (prev : ExactPlane) (l : List ExactPlane)
    (acc : List (Int × Int × Int)) (hok : (checkKPolyArea.buildVerts prev l acc).2 = true) :
    (checkKPolyArea.buildVerts prev l acc).1.length = acc.length + l.length := by
  induction l generalizing prev acc with
  | nil => simp [checkKPolyArea.buildVerts]
  | cons hd tl ih =>
    unfold checkKPolyArea.buildVerts at hok ⊢
    dsimp only at hok ⊢
    by_cases h1 : hd.2.2 ≤ 0
    · simp [h1] at hok
    · simp only [h1, ↓reduceIte] at hok ⊢
      by_cases h2 : (exactVertNum prev hd).2.2 ≤ 0
      · simp [h2] at hok
      · simp only [h2, ↓reduceIte] at hok ⊢
        have hrec := ih hd _ hok
        simp at hrec ⊢; omega

theorem exactPoly_volume_lt {i0 i1 i2 : Nat} {planes : List ExactPlane}
    (hchk : checkKPolyArea i0 i1 i2 planes = true) :
    volume (exactPolySet planes) < ENNReal.ofReal (84408099 / 100000000) := by
  have hO := one_pos_R
  cases hpl : planes with
  | nil => simp [checkKPolyArea, hpl] at hchk
  | cons p0 rest =>
    rw [hpl] at hchk
    set m := (p0 :: rest).length with hm_def
    have hm_pos : 0 < m := by simp [hm_def]
    unfold checkKPolyArea at hchk
    dsimp only at hchk
    set lastP := (p0 :: rest).getLastD p0
    let planeAt : Fin m → ExactPlane := fun k => (p0 :: rest)[k.1]'k.2
    let prevIdx : Fin m → Fin m := fun k =>
      ⟨if k.1 = 0 then m - 1 else k.1 - 1, by
        have hk2 : k.1 < m := k.2
        split_ifs <;> omega⟩
    let nextIdx : Fin m → Fin m := fun k =>
      ⟨(k.1 + 1) % m, Nat.mod_lt _ hm_pos⟩
    have hbuild_spec : ∀ (prev : ExactPlane) (l : List ExactPlane) (acc : List (Int × Int × Int))
        (hr : (checkKPolyArea.buildVerts prev l acc).2 = true),
          (∀ i : Nat, (hi : i < acc.length) →
            (checkKPolyArea.buildVerts prev l acc).1[i]'(by rw [checkKPolyArea_buildVerts_length _ _ _ hr]; omega) =
              acc.reverse[i]'(by simp [hi])) ∧
          (∀ j : Nat, (hj : j < l.length) →
            let pPrev := if h0 : j = 0 then prev else l[j - 1]'(by omega)
            (checkKPolyArea.buildVerts prev l acc).1[acc.length + j]'(by rw [checkKPolyArea_buildVerts_length _ _ _ hr]; omega) =
              exactVertNum pPrev (l[j]'hj) ∧
            0 < (exactVertNum pPrev (l[j]'hj)).2.2 ∧
            0 < (l[j]'hj).2.2) := by
      intro prev l
      induction l generalizing prev with
      | nil =>
        intro acc hr
        exact ⟨fun i hi => by simp [checkKPolyArea.buildVerts], fun j hj => by simp at hj⟩
      | cons hd tl ih =>
        intro acc hr
        unfold checkKPolyArea.buildVerts at hr
        dsimp only at hr
        by_cases hd_le : hd.2.2 ≤ 0
        · simp [hd_le] at hr
        · simp only [hd_le, ↓reduceIte] at hr
          by_cases hdet_le : (exactVertNum prev hd).2.2 ≤ 0
          · simp [hdet_le] at hr
          · simp only [hdet_le, ↓reduceIte] at hr
            have hd_pos : 0 < hd.2.2 := by omega
            have hdet_pos : 0 < (exactVertNum prev hd).2.2 := by omega
            have hstep : checkKPolyArea.buildVerts prev (hd :: tl) acc =
                checkKPolyArea.buildVerts hd tl (exactVertNum prev hd :: acc) := by
              conv_lhs => unfold checkKPolyArea.buildVerts
              simp only [hd_le, hdet_le, ↓reduceIte]
            have hrec := ih hd (exactVertNum prev hd :: acc) hr
            constructor
            · intro i hi
              have h1 := hrec.1 i (by simp; omega)
              simp only [hstep, h1, List.reverse_cons, List.getElem_append_left, List.length_reverse, hi]
            · intro j hj
              cases j with
              | zero =>
                have h1 := hrec.1 acc.length (by simp)
                refine ⟨?_, hdet_pos, hd_pos⟩
                simp only [hstep, Nat.add_zero, h1, List.reverse_cons, List.getElem_append_right,
                  List.length_reverse, le_refl, Nat.sub_self, ↓reduceDIte, List.getElem_cons_zero]
              | succ j' =>
                have h2 := hrec.2 j' (by simp at hj; omega)
                have heq_idx : (exactVertNum prev hd :: acc).length + j' = acc.length + (j' + 1) := by simp; omega
                have hstep_get : (checkKPolyArea.buildVerts prev (hd :: tl) acc).1[acc.length + (j' + 1)]'(by rw [hstep, checkKPolyArea_buildVerts_length _ _ _ hr]; simp at hj ⊢; omega) =
                    (checkKPolyArea.buildVerts hd tl (exactVertNum prev hd :: acc)).1[(exactVertNum prev hd :: acc).length + j']'(by rw [checkKPolyArea_buildVerts_length _ _ _ hr]; simp at hj ⊢; omega) := by
                  simp only [hstep, heq_idx]
                cases j' with
                | zero =>
                  simp only [Nat.add_sub_cancel, ↓reduceDIte, List.getElem_cons_zero, List.getElem_cons_succ, hstep_get] at h2 ⊢
                  exact h2
                | succ j'' =>
                  simp only [Nat.add_sub_cancel, Nat.succ_ne_zero, ↓reduceDIte, List.getElem_cons_succ, hstep_get] at h2 ⊢
                  exact h2
    set vr := checkKPolyArea.buildVerts lastP (p0 :: rest) []
    have hvr_ok : vr.2 = true := by
      by_contra h
      have hbf : vr.2 = false := Bool.eq_false_iff.mpr h
      change (if (!vr.2) = true then false else _) = true at hchk
      simp [hbf] at hchk
    have hvr_len : vr.1.length = m := by
      simpa [vr, hm_def] using checkKPolyArea_buildVerts_length lastP (p0 :: rest) [] hvr_ok
    have hvr_spec := (hbuild_spec lastP (p0 :: rest) [] hvr_ok).2
    have hlast_eq : lastP = (p0 :: rest)[m - 1]'(by omega) := getLastD_cons_eq p0 rest
    have hvr_at : ∀ k : Fin m,
        vr.1[k.1]'(by omega) = exactVertNum (planeAt (prevIdx k)) (planeAt k) ∧
        0 < (exactVertNum (planeAt (prevIdx k)) (planeAt k)).2.2 ∧
        0 < (planeAt k).2.2 := by
      intro k
      have hk := hvr_spec k.1 k.2
      simp only [List.length_nil, Nat.zero_add] at hk
      dsimp only [prevIdx, planeAt] at hk ⊢
      by_cases h0 : k.1 = 0
      · have hk0 : k = ⟨0, hm_pos⟩ := Fin.ext h0
        subst hk0
        simp only [↓reduceDIte, ↓reduceIte] at hk ⊢
        rw [← hlast_eq]
        exact hk
      · simp only [h0, ↓reduceDIte, ↓reduceIte] at hk ⊢
        exact hk
    set okSpan :=
      match vr.1[i0]?, vr.1[i1]?, vr.1[i2]? with
      | some a, some b, some c =>
        decide (a.1 * b.2.1 - a.2.1 * b.1 > 0 &&
                b.1 * c.2.1 - b.2.1 * c.1 > 0 &&
                c.1 * a.2.1 - c.2.1 * a.1 > 0)
      | _, _, _ => false
    have hchk_un : (if (!vr.2) = true then false
        else if (!okSpan) = true then false
        else match vr.1 with
          | [] => false
          | v0 :: _ =>
            (checkKPolyArea.sumEdges v0 vr.1 0).2 &&
            decide ((checkKPolyArea.sumEdges v0 vr.1 0).1 * 100000000 < 84408099 * 2 * ONE)) = true := hchk
    have hokSpan : okSpan = true := by
      by_contra h
      have hbf : okSpan = false := Bool.eq_false_iff.mpr h
      simp [hvr_ok, hbf] at hchk_un
    obtain ⟨v0, vrest, hv_eq⟩ : ∃ v0 vrest, vr.1 = v0 :: vrest := by
      cases h : vr.1 with
      | nil =>
        have : vr.1.length = 0 := by rw [h]; rfl
        omega
      | cons a l => exact ⟨a, l, rfl⟩
    have hv0_eq : v0 = vr.1[0]'(by omega) := by simp [hv_eq]
    have hsum_spec : ∀ (l : List (Int × Int × Int)) (acc : Int),
        (checkKPolyArea.sumEdges v0 l acc).2 = true →
          l ≠ [] →
          (∀ i : Nat, (hi : i < l.length) →
            let a := l[i]'hi
            let b := if h1 : i + 1 < l.length then l[i + 1]'h1 else v0
            0 < a.1 * b.2.1 - a.2.1 * b.1) ∧
          ((∀ i : Nat, (hi : i < l.length) → 0 < (l[i]'hi).2.2) →
            0 < v0.2.2 →
            (acc : ℝ) / (ONE : ℝ) +
              ∑ i ∈ Finset.range l.length,
                (if hi : i < l.length then
                  let a := l[i]'hi
                  let b := if h1 : i + 1 < l.length then l[i + 1]'h1 else v0
                  ((a.1 * b.2.1 - a.2.1 * b.1 : Int) : ℝ) / ((a.2.2 * b.2.2 : Int) : ℝ)
                else 0) ≤ ((checkKPolyArea.sumEdges v0 l acc).1 : ℝ) / (ONE : ℝ)) := by
      intro l
      induction l with
      | nil => intro acc _ hl; exact absurd rfl hl
      | cons a tl ih =>
        intro acc hr _
        cases tl with
        | nil =>
          unfold checkKPolyArea.sumEdges at hr ⊢
          dsimp only at hr ⊢
          by_cases hncr : a.1 * v0.2.1 - a.2.1 * v0.1 ≤ 0
          · simp [hncr] at hr
          · simp only [hncr, ↓reduceIte]
            have hncr_pos : 0 < a.1 * v0.2.1 - a.2.1 * v0.1 := by omega
            refine ⟨?_, ?_⟩
            · intro i hi
              have hi0 : i = 0 := by simp at hi; omega
              subst hi0; simpa using hncr_pos
            · intro hpos hv0p
              have hap : 0 < a.2.2 := hpos 0 (by simp)
              have hden_pos : 0 < (a.2.2 * v0.2.2).natAbs :=
                Int.natAbs_pos.mpr (ne_of_gt (Int.mul_pos hap hv0p))
              have hden_eq : ((a.2.2 * v0.2.2).natAbs : ℝ) = ((a.2.2 * v0.2.2 : Int) : ℝ) := by
                have : ((a.2.2 * v0.2.2).natAbs : Int) = a.2.2 * v0.2.2 :=
                  Int.natAbs_of_nonneg (Int.le_of_lt (Int.mul_pos hap hv0p))
                rw [← Int.cast_natCast, this]
              have hceil := le_divCeilNat ((a.1 * v0.2.1 - a.2.1 * v0.1) * ONE) hden_pos
              rw [hden_eq] at hceil
              have hterm : ((a.1 * v0.2.1 - a.2.1 * v0.1 : Int) : ℝ) / ((a.2.2 * v0.2.2 : Int) : ℝ) ≤
                  ((divCeilNat ((a.1 * v0.2.1 - a.2.1 * v0.1) * ONE) (a.2.2 * v0.2.2).natAbs : Int) : ℝ) / (ONE : ℝ) := by
                have hdp : (0 : ℝ) < ((a.2.2 * v0.2.2 : Int) : ℝ) := by exact_mod_cast Int.mul_pos hap hv0p
                rw [div_le_div_iff₀ hdp hO]
                push_cast at hceil ⊢; linarith only [hceil]
              have hn1 : ¬ (0 + 1 < 1) := by omega
              simp only [List.length_singleton, Finset.sum_range_one, zero_lt_one, ↓reduceDIte,
                hn1, List.getElem_cons_zero]
              rw [Int.cast_add, add_div]; linarith only [hterm]
        | cons b tl2 =>
          unfold checkKPolyArea.sumEdges at hr ⊢
          dsimp only at hr ⊢
          by_cases hncr : a.1 * b.2.1 - a.2.1 * b.1 ≤ 0
          · simp [hncr] at hr
          · simp only [hncr, ↓reduceIte] at hr ⊢
            have hncr_pos : 0 < a.1 * b.2.1 - a.2.1 * b.1 := by omega
            have hrec := ih (acc + divCeilNat ((a.1 * b.2.1 - a.2.1 * b.1) * ONE) (a.2.2 * b.2.2).natAbs) hr
              (List.cons_ne_nil b tl2)
            refine ⟨?_, ?_⟩
            · intro i hi
              cases i with
              | zero => simpa using hncr_pos
              | succ i' =>
                have h1 := hrec.1 i' (by simp at hi ⊢; omega)
                simpa using h1
            · intro hpos hv0p
              have hap : 0 < a.2.2 := hpos 0 (by simp)
              have hbp : 0 < b.2.2 := hpos 1 (by simp)
              have hrec_le := hrec.2 (fun i hi => hpos (i + 1) (by simp at hi ⊢; omega)) hv0p
              have hden_pos : 0 < (a.2.2 * b.2.2).natAbs :=
                Int.natAbs_pos.mpr (ne_of_gt (Int.mul_pos hap hbp))
              have hden_eq : ((a.2.2 * b.2.2).natAbs : ℝ) = ((a.2.2 * b.2.2 : Int) : ℝ) := by
                have : ((a.2.2 * b.2.2).natAbs : Int) = a.2.2 * b.2.2 :=
                  Int.natAbs_of_nonneg (Int.le_of_lt (Int.mul_pos hap hbp))
                rw [← Int.cast_natCast, this]
              have hceil := le_divCeilNat ((a.1 * b.2.1 - a.2.1 * b.1) * ONE) hden_pos
              rw [hden_eq] at hceil
              have hterm : ((a.1 * b.2.1 - a.2.1 * b.1 : Int) : ℝ) / ((a.2.2 * b.2.2 : Int) : ℝ) ≤
                  ((divCeilNat ((a.1 * b.2.1 - a.2.1 * b.1) * ONE) (a.2.2 * b.2.2).natAbs : Int) : ℝ) / (ONE : ℝ) := by
                have hdp : (0 : ℝ) < ((a.2.2 * b.2.2 : Int) : ℝ) := by exact_mod_cast Int.mul_pos hap hbp
                rw [div_le_div_iff₀ hdp hO]
                push_cast at hceil ⊢; linarith only [hceil]
              have hlen : Finset.range (a :: b :: tl2).length = Finset.range ((b :: tl2).length + 1) := rfl
              rw [hlen, Finset.sum_range_succ']
              have hhead : (if hi : 0 < (a :: b :: tl2).length then
                  let a' := (a :: b :: tl2)[0]'hi
                  let b' := if h1 : 0 + 1 < (a :: b :: tl2).length then (a :: b :: tl2)[0 + 1]'h1 else v0
                  ((a'.1 * b'.2.1 - a'.2.1 * b'.1 : Int) : ℝ) / ((a'.2.2 * b'.2.2 : Int) : ℝ) else 0) =
                  ((a.1 * b.2.1 - a.2.1 * b.1 : Int) : ℝ) / ((a.2.2 * b.2.2 : Int) : ℝ) := by simp
              have htail : ∑ x ∈ Finset.range (b :: tl2).length,
                  (if hi : x + 1 < (a :: b :: tl2).length then
                    let a' := (a :: b :: tl2)[x + 1]'hi
                    let b' := if h1 : x + 1 + 1 < (a :: b :: tl2).length then (a :: b :: tl2)[x + 1 + 1]'h1 else v0
                    ((a'.1 * b'.2.1 - a'.2.1 * b'.1 : Int) : ℝ) / ((a'.2.2 * b'.2.2 : Int) : ℝ) else 0) =
                  ∑ x ∈ Finset.range (b :: tl2).length,
                  (if hi : x < (b :: tl2).length then
                    let a' := (b :: tl2)[x]'hi
                    let b' := if h1 : x + 1 < (b :: tl2).length then (b :: tl2)[x + 1]'h1 else v0
                    ((a'.1 * b'.2.1 - a'.2.1 * b'.1 : Int) : ℝ) / ((a'.2.2 * b'.2.2 : Int) : ℝ) else 0) := by
                refine Finset.sum_congr rfl fun x hx => ?_
                have hxlt : x < (b :: tl2).length := Finset.mem_range.mp hx
                have hx1 : x + 1 < (a :: b :: tl2).length := by simp only [List.length_cons] at hxlt ⊢; omega
                simp only [hxlt, hx1, ↓reduceDIte, List.getElem_cons_succ]
                by_cases h2 : x + 1 < (b :: tl2).length
                · have h2' : x + 1 + 1 < (a :: b :: tl2).length := by simp only [List.length_cons] at h2 ⊢; omega
                  simp only [h2, h2', ↓reduceDIte]
                · have h2' : ¬ (x + 1 + 1 < (a :: b :: tl2).length) := by simp only [List.length_cons] at h2 ⊢; omega
                  simp only [h2, h2', ↓reduceDIte]
              rw [hhead, htail]
              rw [Int.cast_add, add_div] at hrec_le
              linarith only [hterm, hrec_le]
    set sr := checkKPolyArea.sumEdges v0 vr.1 0
    have hsr_both : sr.2 = true ∧ sr.1 * 100000000 < 84408099 * 2 * ONE := by
      simp only [hvr_ok, hokSpan, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hchk_un
      rw [hv_eq] at hchk_un
      simpa [sr, hv_eq, Bool.and_eq_true, decide_eq_true_eq] using hchk_un
    have hsr_spec := hsum_spec vr.1 0 hsr_both.1 (by rw [hv_eq]; exact List.cons_ne_nil _ _)
    have hpos_all : ∀ i : Nat, (hi : i < vr.1.length) → 0 < (vr.1[i]'hi).2.2 := by
      intro i hi
      have := hvr_at ⟨i, by omega⟩
      rw [this.1]; exact this.2.1
    have hv0_pos : 0 < v0.2.2 := by rw [hv0_eq]; exact hpos_all 0 (by omega)
    have hsum_le := hsr_spec.2 hpos_all hv0_pos
    let v : Fin m → Plane := fun k => exactVertReal (planeAt (prevIdx k)) (planeAt k)
    let n : Fin m → Plane := fun k => planeVec (planeAt k)
    let d : Fin m → ℝ := fun k => planeOff (planeAt k)
    have hK_all : ∀ p ∈ exactPolySet (p0 :: rest), ∀ k : Fin m, dot2 (n k) p ≤ d k := fun p hp k =>
      hp (planeAt k) (List.getElem_mem k.2)
    have hd_pos : ∀ k : Fin m, 0 < d k := fun k =>
      div_pos (by exact_mod_cast (hvr_at k).2.2) hO
    have hprev_next : ∀ k : Fin m, prevIdx (nextIdx k) = k := by
      intro k; ext; dsimp only [prevIdx, nextIdx]
      by_cases hlast : k.1 + 1 = m
      · have hm0 : (k.1 + 1) % m = 0 := by rw [hlast, Nat.mod_self]
        simp [hm0]; omega
      · have hlt : k.1 + 1 < m := by omega
        have hmod : (k.1 + 1) % m = k.1 + 1 := Nat.mod_eq_of_lt hlt
        simp [hmod]
    have hcross_pos : ∀ k : Fin m, 0 < cross2 (v k) (v (nextIdx k)) := by
      intro k
      have hk := hvr_at k
      have hkn := hvr_at (nextIdx k)
      have hkn_det : 0 < (exactVertNum (planeAt k) (planeAt (nextIdx k))).2.2 := by
        have := hkn.2.1; rwa [hprev_next k] at this
      have hcr_eq : cross2 (v k) (v (nextIdx k)) =
          (((vr.1[k.1]'(by omega)).1 * (vr.1[(nextIdx k).1]'(by omega)).2.1 -
            (vr.1[k.1]'(by omega)).2.1 * (vr.1[(nextIdx k).1]'(by omega)).1 : Int) : ℝ) /
          (((vr.1[k.1]'(by omega)).2.2 * (vr.1[(nextIdx k).1]'(by omega)).2.2 : Int) : ℝ) := by
        dsimp only [v]
        rw [hk.1, hkn.1, hprev_next k]
        exact cross2_exactVertReal hk.2.1 hkn_det
      rw [hcr_eq]
      have hnum_pos : 0 < (vr.1[k.1]'(by omega)).1 * (vr.1[(nextIdx k).1]'(by omega)).2.1 -
          (vr.1[k.1]'(by omega)).2.1 * (vr.1[(nextIdx k).1]'(by omega)).1 := by
        have h1 := hsr_spec.1 k.1 (by omega)
        dsimp only at h1
        by_cases hlast : k.1 + 1 < vr.1.length
        · have hmod : (nextIdx k).1 = k.1 + 1 := Nat.mod_eq_of_lt (by omega)
          simpa [hlast, hmod] using h1
        · have hmod : (nextIdx k).1 = 0 := by
            have : k.1 + 1 = m := by omega
            simp [nextIdx, this]
          simpa [hlast, hmod, hv0_eq] using h1
      exact div_pos (by exact_mod_cast hnum_pos)
        (by exact_mod_cast Int.mul_pos (hpos_all k.1 (by omega)) (hpos_all (nextIdx k).1 (by omega)))
    have hspan : ∀ p : Plane,
        (∃ i : Fin m, 0 ≤ cross2 (v i) p) ∧ (∃ j : Fin m, cross2 (v j) p ≤ 0) := by
      cases hs0 : vr.1[i0]? with
      | none => simp [okSpan, hs0] at hokSpan
      | some a =>
        cases hs1 : vr.1[i1]? with
        | none => simp [okSpan, hs0, hs1] at hokSpan
        | some b =>
          cases hs2 : vr.1[i2]? with
          | none => simp [okSpan, hs0, hs1, hs2] at hokSpan
          | some c =>
            simp only [okSpan, hs0, hs1, hs2, decide_eq_true_eq, Bool.and_eq_true] at hokSpan
            have hi0 : i0 < m := by
              by_contra h; rw [List.getElem?_eq_none (by omega)] at hs0; cases hs0
            have hi1 : i1 < m := by
              by_contra h; rw [List.getElem?_eq_none (by omega)] at hs1; cases hs1
            have hi2 : i2 < m := by
              by_contra h; rw [List.getElem?_eq_none (by omega)] at hs2; cases hs2
            set k0 : Fin m := ⟨i0, hi0⟩
            set k1 : Fin m := ⟨i1, hi1⟩
            set k2 : Fin m := ⟨i2, hi2⟩
            have ha_eq : a = exactVertNum (planeAt (prevIdx k0)) (planeAt k0) := by
              rw [List.getElem?_eq_getElem (by omega)] at hs0
              exact (Option.some.inj hs0).symm.trans (hvr_at k0).1
            have hb_eq : b = exactVertNum (planeAt (prevIdx k1)) (planeAt k1) := by
              rw [List.getElem?_eq_getElem (by omega)] at hs1
              exact (Option.some.inj hs1).symm.trans (hvr_at k1).1
            have hc_eq : c = exactVertNum (planeAt (prevIdx k2)) (planeAt k2) := by
              rw [List.getElem?_eq_getElem (by omega)] at hs2
              exact (Option.some.inj hs2).symm.trans (hvr_at k2).1
            have hcr_pair : ∀ (x y : Fin m) (u w : Int × Int × Int),
                u = exactVertNum (planeAt (prevIdx x)) (planeAt x) →
                w = exactVertNum (planeAt (prevIdx y)) (planeAt y) →
                u.1 * w.2.1 - u.2.1 * w.1 > 0 → 0 < cross2 (v x) (v y) := by
              intro x y u w hu hw hpos
              have hx := (hvr_at x).2.1
              have hy := (hvr_at y).2.1
              have h1 : (u.2.2 : ℝ) ≠ 0 := by rw [hu]; exact_mod_cast (ne_of_gt hx)
              have h2 : (w.2.2 : ℝ) ≠ 0 := by rw [hw]; exact_mod_cast (ne_of_gt hy)
              have heq : cross2 (v x) (v y) = ((u.1 * w.2.1 - u.2.1 * w.1 : Int) : ℝ) / ((u.2.2 * w.2.2 : Int) : ℝ) := by
                dsimp only [v]; unfold cross2 exactVertReal; rw [← hu, ← hw]; dsimp only; push_cast; field_simp [h1, h2]
              rw [heq]
              exact div_pos (by exact_mod_cast hpos)
                (by rw [hu, hw]; exact_mod_cast Int.mul_pos hx hy)
            have hab := hcr_pair k0 k1 a b ha_eq hb_eq hokSpan.1.1
            have hbc := hcr_pair k1 k2 b c hb_eq hc_eq hokSpan.1.2
            have hca := hcr_pair k2 k0 c a hc_eq ha_eq hokSpan.2
            intro p
            obtain ⟨hpos, hneg⟩ := span_of_three_pos_cross hab hbc hca p
            constructor
            · rcases hpos with h | h | h
              · exact ⟨k0, h⟩
              · exact ⟨k1, h⟩
              · exact ⟨k2, h⟩
            · rcases hneg with h | h | h
              · exact ⟨k0, h⟩
              · exact ⟨k1, h⟩
              · exact ⟨k2, h⟩
    have hvol_le := volume_convexPolygon_le hm_pos v n d (exactPolySet (p0 :: rest))
      hK_all hd_pos hcross_pos
      (fun k => exactVertReal_dot_right (ne_of_gt (hvr_at k).2.1))
      (fun k => by
        change dot2 (planeVec (planeAt k)) (exactVertReal (planeAt (prevIdx (nextIdx k))) (planeAt (nextIdx k))) = planeOff (planeAt k)
        have h := exactVertReal_dot_left (ne_of_gt (hvr_at (nextIdx k)).2.1)
        rw [hprev_next k] at h ⊢; exact h)
      hspan
    have hsum_eq : ∑ k : Fin m, cross2 (v k) (v (nextIdx k)) =
        ∑ i ∈ Finset.range vr.1.length,
          (if hi : i < vr.1.length then
            let a := vr.1[i]'hi
            let b := if h1 : i + 1 < vr.1.length then vr.1[i + 1]'h1 else v0
            ((a.1 * b.2.1 - a.2.1 * b.1 : Int) : ℝ) / ((a.2.2 * b.2.2 : Int) : ℝ)
          else 0) := by
      have hfin_eq : ∑ k : Fin m, cross2 (v k) (v (nextIdx k)) =
          ∑ i ∈ Finset.range m,
            (if hi : i < m then
              let k : Fin m := ⟨i, hi⟩
              cross2 (v k) (v (nextIdx k))
            else 0) := by
        rw [← Fin.sum_univ_eq_sum_range (fun i =>
          if hi : i < m then let k : Fin m := ⟨i, hi⟩; cross2 (v k) (v (nextIdx k)) else 0) m]
        refine Finset.sum_congr rfl fun k _ => ?_
        simp only [k.2, ↓reduceDIte, Fin.eta]
      rw [hfin_eq]
      have hrg : Finset.range m = Finset.range vr.1.length := by rw [hvr_len]
      rw [hrg]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hivr : i < vr.1.length := Finset.mem_range.mp hi
      have him : i < m := by omega
      simp only [him, hivr, ↓reduceDIte]
      set k : Fin m := ⟨i, him⟩
      have hk := hvr_at k
      have hkn := hvr_at (nextIdx k)
      have hkn_det : 0 < (exactVertNum (planeAt k) (planeAt (nextIdx k))).2.2 := by
        have := hkn.2.1; rwa [hprev_next k] at this
      have hcr : cross2 (v k) (v (nextIdx k)) =
          (((vr.1[k.1]'(by omega)).1 * (vr.1[(nextIdx k).1]'(by omega)).2.1 -
            (vr.1[k.1]'(by omega)).2.1 * (vr.1[(nextIdx k).1]'(by omega)).1 : Int) : ℝ) /
          (((vr.1[k.1]'(by omega)).2.2 * (vr.1[(nextIdx k).1]'(by omega)).2.2 : Int) : ℝ) := by
        dsimp only [v]; rw [hk.1, hkn.1, hprev_next k]
        exact cross2_exactVertReal hk.2.1 hkn_det
      rw [hcr]
      by_cases hlast : i + 1 < vr.1.length
      · have hmod : (nextIdx k).1 = i + 1 := by
          dsimp only [nextIdx, k]; exact Nat.mod_eq_of_lt (by have := hvr_len; omega)
        simp [k, hlast, hmod]
      · have hmod : (nextIdx k).1 = 0 := by
          have : i + 1 = m := by have := hvr_len; omega
          simp [nextIdx, k, this]
        simp [k, hlast, hmod, hv0_eq]
    have hsum_div : (∑ k : Fin m, cross2 (v k) (v (nextIdx k)) / 2) =
        (∑ k : Fin m, cross2 (v k) (v (nextIdx k))) / 2 := by
      rw [Finset.sum_div]
    have harea_lt : (∑ k : Fin m, cross2 (v k) (v (nextIdx k))) / 2 < 84408099 / 100000000 := by
      have hsum_bound : ∑ k : Fin m, cross2 (v k) (v (nextIdx k)) ≤ (sr.1 : ℝ) / (ONE : ℝ) := by
        rw [hsum_eq]; simpa using hsum_le
      have hsr_lt : (sr.1 : ℝ) / (2 * (ONE : ℝ)) < 84408099 / 100000000 := by
        rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
        have hltR : (sr.1 : ℝ) * 100000000 < 84408099 * 2 * (ONE : ℝ) := by exact_mod_cast hsr_both.2
        linarith only [hltR]
      have hdiv2 : (sr.1 : ℝ) / (ONE : ℝ) / 2 = (sr.1 : ℝ) / (2 * (ONE : ℝ)) := by ring
      linarith only [hsum_bound, hsr_lt, hdiv2]
    calc volume (exactPolySet (p0 :: rest))
        ≤ ENNReal.ofReal (∑ k : Fin m, cross2 (v k) (v (nextIdx k)) / 2) := hvol_le
      _ = ENNReal.ofReal ((∑ k : Fin m, cross2 (v k) (v (nextIdx k))) / 2) := by rw [hsum_div]
      _ < ENNReal.ofReal (84408099 / 100000000) :=
          (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr harea_lt


end C13b
