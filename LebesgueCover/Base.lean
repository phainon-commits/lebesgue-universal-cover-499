/- Adapted from G. Du's C_13b upper-bound formalization (Apache-2.0).
   Modified for the three-orientation rational 499-gon. See NOTICE. -/
module

public import LebesgueCover.AngleSelect
public import LebesgueCover.ConstantWidth
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv


@[expose] public section

open Real Complex

namespace C13b.ZG


noncomputable def Jvec (z : Plane) : Plane := ⟨-z.im, z.re⟩

@[simp] lemma Jvec_re (z : Plane) : (Jvec z).re = -z.im := rfl
@[simp] lemma Jvec_im (z : Plane) : (Jvec z).im = z.re := rfl

lemma norm_Jvec (z : Plane) : ‖Jvec z‖ = ‖z‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.sq_norm,
      Complex.normSq_apply, Complex.normSq_apply]
  simp [Jvec]; ring

lemma dot2_Jvec_left (u v : Plane) : dot2 (Jvec u) v = cross2 u v := by
  simp [dot2, cross2, Jvec]; ring

lemma dot2_Jvec_self (u : Plane) : dot2 (Jvec u) u = 0 := by
  simp [dot2, Jvec]; ring

lemma dot2_Jvec_Jvec (u v : Plane) : dot2 (Jvec u) (Jvec v) = dot2 u v := by
  simp [dot2, Jvec]; ring

lemma cross2_Jvec_left (u v : Plane) : cross2 (Jvec u) v = -dot2 u v := by
  simp [cross2, dot2, Jvec]; ring

lemma ortho_decomp {e : Plane} (he : ‖e‖ = 1) (z : Plane) :
    z = dot2 e z • e + dot2 (Jvec e) z • Jvec e := by
  have h1 : e.re ^ 2 + e.im ^ 2 = 1 := by
    have := congrArg (· ^ 2) he
    rw [Complex.sq_norm, Complex.normSq_apply] at this; linarith
  apply Complex.ext
  · simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, dot2, Jvec]
    linear_combination -z.re * h1
  · simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, dot2, Jvec]
    linear_combination -z.im * h1

noncomputable def S_R (z : Plane) : Plane := reflIso (Real.pi / 3) z

lemma cos_two_pi_div_three : Real.cos (2 * Real.pi / 3) = -(1 / 2 : ℝ) := by
  rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub, Real.cos_pi_div_three]

lemma sin_two_pi_div_three : Real.sin (2 * Real.pi / 3) = Real.sqrt 3 / 2 := by
  rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.sin_pi_sub, Real.sin_pi_div_three]

lemma S_R_re (z : Plane) : (S_R z).re = -z.re / 2 + z.im * (Real.sqrt 3 / 2) := by
  rw [S_R, reflIso_apply, show 2 * (Real.pi / 3) = 2 * Real.pi / 3 by ring]
  simp only [Complex.mul_re, unitVec, Complex.conj_re, Complex.conj_im,
    cos_two_pi_div_three, sin_two_pi_div_three]
  ring

lemma S_R_im (z : Plane) : (S_R z).im = z.re * (Real.sqrt 3 / 2) + z.im / 2 := by
  rw [S_R, reflIso_apply, show 2 * (Real.pi / 3) = 2 * Real.pi / 3 by ring]
  simp only [Complex.mul_im, unitVec, Complex.conj_re, Complex.conj_im,
    cos_two_pi_div_three, sin_two_pi_div_three]
  ring

lemma S_R_invol (z : Plane) : S_R (S_R z) = z := (reflIso (Real.pi / 3)).left_inv z

lemma dot2_S_R (x y : Plane) : dot2 (S_R x) (S_R y) = dot2 x y := by
  have hs : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  simp only [dot2, S_R_re, S_R_im]
  ring_nf; rw [hs]; ring

lemma dot2_S_R_left (x y : Plane) : dot2 (S_R x) y = dot2 x (S_R y) := by
  conv_lhs => rw [← S_R_invol y]
  exact dot2_S_R x (S_R y)

lemma S_R_unitVec (θ : ℝ) : S_R (unitVec θ) = unitVec (2 * Real.pi / 3 - θ) := by
  apply Complex.ext <;> simp only [S_R_re, S_R_im, unitVec, Real.cos_sub, Real.sin_sub,
    cos_two_pi_div_three, sin_two_pi_div_three] <;> ring

lemma S_R_add (x y : Plane) : S_R (x + y) = S_R x + S_R y := by
  apply Complex.ext <;> simp only [S_R_re, S_R_im, Complex.add_re, Complex.add_im] <;> ring

lemma S_R_neg (x : Plane) : S_R (-x) = -S_R x := by
  apply Complex.ext <;> simp only [S_R_re, S_R_im, Complex.neg_re, Complex.neg_im] <;> ring

lemma S_R_smul (c : ℝ) (x : Plane) : S_R (c • x) = c • S_R x := by
  apply Complex.ext <;> simp only [S_R_re, S_R_im, Complex.real_smul, Complex.mul_re,
    Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im] <;> ring


noncomputable def r3h : ℝ := Real.sqrt 3 / 2

noncomputable def u_R : Plane := ⟨1, 0⟩
noncomputable def v_R : Plane := ⟨1 / 2, r3h⟩
noncomputable def w_R : Plane := ⟨-(1 / 2), r3h⟩
noncomputable def j_R : Plane := Jvec v_R
noncomputable def k_R : Plane := -Jvec w_R

lemma u_R_eq_unitVec : u_R = unitVec 0 := by
  apply Complex.ext <;> simp [u_R, unitVec]
lemma v_R_eq_unitVec : v_R = unitVec (Real.pi / 3) := by
  apply Complex.ext <;> simp [v_R, r3h, unitVec, Real.cos_pi_div_three, Real.sin_pi_div_three]
lemma w_R_eq_unitVec : w_R = unitVec (2 * Real.pi / 3) := by
  apply Complex.ext <;> simp [w_R, r3h, unitVec, cos_two_pi_div_three, sin_two_pi_div_three]
lemma neg_u_R_eq_unitVec : -u_R = unitVec Real.pi := by
  apply Complex.ext <;> simp [u_R, unitVec]
lemma neg_v_R_eq_unitVec : -v_R = unitVec (-2 * Real.pi / 3) := by
  rw [v_R_eq_unitVec, ← unitVec_add_pi]
  have h : Real.pi / 3 + Real.pi = -2 * Real.pi / 3 + 2 * Real.pi := by ring
  apply Complex.ext <;> simp [unitVec, h]
lemma neg_w_R_eq_unitVec : -w_R = unitVec (-Real.pi / 3) := by
  rw [w_R_eq_unitVec, ← unitVec_add_pi]
  have h : 2 * Real.pi / 3 + Real.pi = -Real.pi / 3 + 2 * Real.pi := by ring
  apply Complex.ext <;> simp [unitVec, h]

lemma norm_u_R : ‖u_R‖ = 1 := u_R_eq_unitVec ▸ norm_unitVec 0
lemma norm_v_R : ‖v_R‖ = 1 := v_R_eq_unitVec ▸ norm_unitVec _
lemma norm_w_R : ‖w_R‖ = 1 := w_R_eq_unitVec ▸ norm_unitVec _
lemma norm_j_R : ‖j_R‖ = 1 := by rw [j_R, norm_Jvec, norm_v_R]
lemma norm_k_R : ‖k_R‖ = 1 := by rw [k_R, norm_neg, norm_Jvec, norm_w_R]

lemma dot2_v_j : dot2 v_R j_R = 0 := by simp [dot2, v_R, j_R, Jvec]; ring
lemma dot2_w_k : dot2 w_R k_R = 0 := by simp [dot2, w_R, k_R, Jvec]; ring

noncomputable def M_R (d : ℝ) : Plane := ⟨-(1 / 2), d⟩
noncomputable def N_R (b : ℝ) : Plane := (-(1 / 2 : ℝ)) • v_R + b • j_R
noncomputable def L_R (c : ℝ) : Plane := (-(1 / 2 : ℝ)) • w_R + c • k_R

lemma S_R_M (d : ℝ) : S_R (M_R d) = L_R d := by
  apply Complex.ext <;> simp [M_R, L_R, w_R, k_R, Jvec, r3h, S_R_re, S_R_im] <;> ring

lemma S_R_L (c : ℝ) : S_R (L_R c) = M_R c := by rw [← S_R_M, S_R_invol]

lemma S_R_N (b : ℝ) : S_R (N_R b) = N_R (-b) := by
  have hs : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  apply Complex.ext <;> (simp only [N_R, v_R, j_R, Jvec, r3h, S_R_re, S_R_im,
    Complex.add_re, Complex.add_im, Complex.real_smul, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im]; ring_nf; rw [hs]; ring)

noncomputable def D_R (c : ℝ) : ℝ :=
  (L_R c).im + Real.sqrt (1 - ((L_R c).re + 1 / 2) ^ 2)

noncomputable def meetR (m l : Plane) : Plane :=
  let h := l - m
  (1 / 2 : ℝ) • (m + l) + Real.sqrt (1 / dot2 h h - 1 / 4) • Jvec h

noncomputable def halfAngleR (m : ℝ) : Plane :=
  ⟨(1 - m ^ 2) / (1 + m ^ 2), 2 * m / (1 + m ^ 2)⟩

noncomputable def lineInterR (n1 : Plane) (d1 : ℝ) (n2 : Plane) (d2 : ℝ) : Plane :=
  let dt := cross2 n1 n2
  ⟨(d1 * n2.im - d2 * n1.im) / dt, (n1.re * d2 - n2.re * d1) / dt⟩

lemma lineInterR_dot_left {n1 n2 : Plane} {d1 d2 : ℝ} (h : cross2 n1 n2 ≠ 0) :
    dot2 n1 (lineInterR n1 d1 n2 d2) = d1 := by
  simp only [dot2, lineInterR, cross2] at h ⊢; field_simp; ring

lemma lineInterR_dot_right {n1 n2 : Plane} {d1 d2 : ℝ} (h : cross2 n1 n2 ≠ 0) :
    dot2 n2 (lineInterR n1 d1 n2 d2) = d2 := by
  simp only [dot2, lineInterR, cross2] at h ⊢
  rw [← mul_div_assoc, ← mul_div_assoc, ← add_div, div_eq_iff h]; ring

lemma norm_meetR_left {m l : Plane} (hh : 0 < dot2 (l - m) (l - m))
    (hr : 0 ≤ 1 / dot2 (l - m) (l - m) - 1 / 4) : ‖meetR m l - m‖ = 1 := by
  set h := l - m
  set s := Real.sqrt (1 / dot2 h h - 1 / 4)
  have hs2 : s ^ 2 = 1 / dot2 h h - 1 / 4 := Real.sq_sqrt hr
  have hsq : ‖meetR m l - m‖ ^ 2 = 1 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    have hre : (meetR m l - m).re = h.re / 2 - s * h.im := by
      simp [meetR, h, s, Jvec]; ring
    have him : (meetR m l - m).im = h.im / 2 + s * h.re := by
      simp [meetR, h, s, Jvec]; ring
    rw [hre, him]
    have hd : h.re * h.re + h.im * h.im = dot2 h h := rfl
    have h2 : (1 / 4 + s ^ 2) * dot2 h h = 1 := by rw [hs2]; field_simp [hh.ne']; ring
    nlinarith
  nlinarith [norm_nonneg (meetR m l - m)]

lemma norm_meetR_right {m l : Plane} (hh : 0 < dot2 (l - m) (l - m))
    (hr : 0 ≤ 1 / dot2 (l - m) (l - m) - 1 / 4) : ‖meetR m l - l‖ = 1 := by
  set h := l - m
  set s := Real.sqrt (1 / dot2 h h - 1 / 4)
  have hs2 : s ^ 2 = 1 / dot2 h h - 1 / 4 := Real.sq_sqrt hr
  have hsq : ‖meetR m l - l‖ ^ 2 = 1 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    have hre : (meetR m l - l).re = -h.re / 2 - s * h.im := by
      simp [meetR, h, s, Jvec]; ring
    have him : (meetR m l - l).im = -h.im / 2 + s * h.re := by
      simp [meetR, h, s, Jvec]; ring
    rw [hre, him]
    have hd : h.re * h.re + h.im * h.im = dot2 h h := rfl
    have h2 : (1 / 4 + s ^ 2) * dot2 h h = 1 := by rw [hs2]; field_simp [hh.ne']; ring
    nlinarith
  nlinarith [norm_nonneg (meetR m l - l)]

lemma unitVec_two_arctan (m : ℝ) : unitVec (2 * Real.arctan m) = halfAngleR m := by
  have hd : 0 < 1 + m ^ 2 := by positivity
  have hsq : Real.sqrt (1 + m ^ 2) ^ 2 = 1 + m ^ 2 := Real.sq_sqrt hd.le
  apply Complex.ext
  · simp only [unitVec, halfAngleR, Real.cos_two_mul, Real.cos_arctan, one_div, inv_pow, hsq]
    field_simp [hd.ne']; ring
  · simp only [unitVec, halfAngleR, Real.sin_two_mul, Real.sin_arctan, Real.cos_arctan]
    have : m / Real.sqrt (1 + m ^ 2) * (1 / Real.sqrt (1 + m ^ 2)) = m / (Real.sqrt (1 + m ^ 2) ^ 2) := by ring
    rw [mul_assoc, this, hsq]; ring

lemma norm_halfAngleR (m : ℝ) : ‖halfAngleR m‖ = 1 := by
  rw [← unitVec_two_arctan]; exact norm_unitVec _

lemma halfAngleR_neg (m : ℝ) : halfAngleR (-m) = ⟨(halfAngleR m).re, -(halfAngleR m).im⟩ := by
  apply Complex.ext <;> simp [halfAngleR]; ring


lemma unitVec_add_mul (α β : ℝ) : unitVec α * unitVec β = unitVec (α + β) := by
  apply Complex.ext <;> simp [unitVec, Real.cos_add, Real.sin_add]; ring


open Set
lemma regHex_abs_re_im {z : Plane} (hz : z ∈ regHex) : |z.re| ≤ 1 / 2 ∧ |z.im| ≤ 3 / 5 := by
  have hre1 : z.re ≤ 1 / 2 := by simpa [dot2, unitVec] using hz.1
  have hre2 : -(1 / 2 : ℝ) ≤ z.re := by
    have h : -z.re ≤ 1 / 2 := by simpa [dot2, unitVec] using hz.2.2.2.1
    linarith
  have hn := regHex_norm_le hz
  have him : |z.im| ≤ 3 / 5 := by
    have h1 : |z.im| ≤ ‖z‖ := Complex.abs_im_le_norm z
    have hs3p : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have h2 : 1 / Real.sqrt 3 ≤ 3 / 5 := by
      rw [div_le_iff₀ hs3p]; nlinarith only [hs3, hs3p]
    linarith
  exact ⟨abs_le.mpr ⟨hre2, hre1⟩, him⟩

lemma reflIso_pi_div_three_regHex {p : Plane} (hp : p ∈ regHex) : S_R p ∈ regHex := by
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := hp
  have h6 : ∀ a : ℝ, dot2 (unitVec a) (S_R p) = dot2 (unitVec (2 * Real.pi / 3 - a)) p := fun a => by
    rw [S_R, dot2_unitVec_reflIso]; congr 2; ring
  have hper : ∀ α β : ℝ, (∃ k : ℤ, α = β + k * (2 * Real.pi)) → unitVec α = unitVec β := by
    rintro α β ⟨k, rfl⟩
    apply Complex.ext <;> simp [unitVec, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [h6 0, show 2 * Real.pi / 3 - 0 = 2 * Real.pi / 3 by ring]; exact h2
  · rw [h6 _, show 2 * Real.pi / 3 - Real.pi / 3 = Real.pi / 3 by ring]; exact h1
  · rw [h6 _, show 2 * Real.pi / 3 - 2 * Real.pi / 3 = 0 by ring]; exact h0
  · rw [h6 _, show 2 * Real.pi / 3 - Real.pi = -Real.pi / 3 by ring]; exact h5
  · rw [h6 _, hper _ (-2 * Real.pi / 3) ⟨1, by push_cast; ring⟩]; exact h4
  · rw [h6 _, show 2 * Real.pi / 3 - -Real.pi / 3 = Real.pi by ring]; exact h3

lemma reflIso_k_pi_div_six_regHex (k : ℤ) {p : Plane} (hp : p ∈ regHex) :
    reflIso (k * (Real.pi / 6)) p ∈ regHex := by
  have heq : reflIso (k * (Real.pi / 6)) p = rotIso (((k - 2 : ℤ) : ℝ) * (Real.pi / 3)) (S_R p) := by
    simp only [reflIso_apply, rotIso_apply, S_R, ← mul_assoc]
    congr 1; rw [unitVec_add_mul]; congr 1; push_cast; ring
  rw [heq]; exact rotIso_k_pi_div_three_regHex (k - 2) (reflIso_pi_div_three_regHex hp)

lemma zero_mem_of_regHex {M : Set Plane} (hM : IsOrbiform M) (hsub : M ⊆ regHex) :
    (0 : Plane) ∈ M := by
  apply hM.2.2; intro x hx
  rw [Complex.dist_eq, zero_sub, norm_neg]
  have hn := regHex_norm_le (hsub hx)
  have hs3p : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h2 : 1 / Real.sqrt 3 ≤ 1 := by rw [div_le_one hs3p]; nlinarith only [hs3, hs3p]
  linarith

lemma exists_support_eq_half {M : Set Plane} (hM : IsOrbiform M)
    {e : Plane} (he : ‖e‖ = 1) (hp : ∀ x ∈ M, dot2 e x ≤ 1 / 2)
    (hm : ∀ x ∈ M, dot2 (-e) x ≤ 1 / 2) :
    ∃ x ∈ M, dot2 (-e) x = 1 / 2 ∧ x + e ∈ M := by
  have hne : ‖-e‖ = 1 := by rwa [norm_neg]
  have hcw := hM.constant_width he
  have h1 : supportFn M e ≤ 1 / 2 := (hM.supportFn_le_iff e _).mpr hp
  have h2 : supportFn M (-e) ≤ 1 / 2 := (hM.supportFn_le_iff (-e) _).mpr hm
  have heq : supportFn M (-e) = 1 / 2 := by linarith
  obtain ⟨x, hx, hxd, hxmax⟩ := hM.exists_support_point (-e)
  have hxm := hM.sub_unit_mem_of_support hne hx hxmax
  rw [sub_neg_eq_add] at hxm
  exact ⟨x, hx, hxd.trans heq, hxm⟩

lemma exists_support_params {M : Set Plane} (hM : IsOrbiform M) (hsub : M ⊆ regHex) :
    ∃ b c d : ℝ,
      N_R b ∈ M ∧ L_R c ∈ M ∧ M_R d ∈ M ∧
      M_R d + u_R ∈ M ∧ N_R b + v_R ∈ M ∧ L_R c + w_R ∈ M := by
  obtain ⟨xu, hxu, hxu_d, hxu_p⟩ := exists_support_eq_half hM norm_u_R
    (fun x hx => by simpa [u_R_eq_unitVec] using (hsub hx).1)
    (fun x hx => by simpa [neg_u_R_eq_unitVec] using (hsub hx).2.2.2.1)
  obtain ⟨xv, hxv, hxv_d, hxv_p⟩ := exists_support_eq_half hM norm_v_R
    (fun x hx => by simpa [v_R_eq_unitVec] using (hsub hx).2.1)
    (fun x hx => by simpa [neg_v_R_eq_unitVec] using (hsub hx).2.2.2.2.1)
  obtain ⟨xw, hxw, hxw_d, hxw_p⟩ := exists_support_eq_half hM norm_w_R
    (fun x hx => by simpa [w_R_eq_unitVec] using (hsub hx).2.2.1)
    (fun x hx => by simpa [neg_w_R_eq_unitVec] using (hsub hx).2.2.2.2.2)
  have hN : xv = N_R (dot2 j_R xv) := by
    have hd := ortho_decomp norm_v_R xv
    rw [dot2_neg_left] at hxv_d
    rw [show dot2 v_R xv = -(1 / 2) by linarith] at hd
    exact hd
  have hL : xw = L_R (dot2 k_R xw) := by
    have hd := ortho_decomp norm_w_R xw
    rw [dot2_neg_left] at hxw_d
    rw [show dot2 w_R xw = -(1 / 2) by linarith] at hd
    have hk : dot2 (Jvec w_R) xw • Jvec w_R = dot2 k_R xw • k_R := by
      simp only [k_R, dot2_neg_left, neg_smul, smul_neg, neg_neg]
    rw [hk] at hd; exact hd
  have hM' : xu = M_R xu.im := by
    apply Complex.ext
    · simp only [dot2, u_R, Complex.neg_re, Complex.neg_im, neg_mul, one_mul] at hxu_d
      simp only [M_R]; linarith
    · rfl
  exact ⟨dot2 j_R xv, dot2 k_R xw, xu.im,
    hN ▸ hxv, hL ▸ hxw, hM' ▸ hxu, hM' ▸ hxu_p, hN ▸ hxv_p, hL ▸ hxw_p⟩

lemma norm_sub_le_one {M : Set Plane} (hM : IsOrbiform M) {x y : Plane}
    (hx : x ∈ M) (hy : y ∈ M) : ‖x - y‖ ≤ 1 := by
  simpa [Complex.dist_eq] using hM.2.1 x hx y hy

lemma dot2_sub_le_one {M : Set Plane} (hM : IsOrbiform M) {e x y : Plane}
    (he : ‖e‖ = 1) (hx : x ∈ M) (hy : y ∈ M) : dot2 e (x - y) ≤ 1 :=
  (dot2_le_norm_of_unit he _).trans (norm_sub_le_one hM hx hy)

lemma exists_on_half_line {M : Set Plane} (hM : IsOrbiform M) (hsub : M ⊆ regHex)
    {e : Plane} (hge : 1 / 2 ≤ supportFn M e) : ∃ y ∈ M, dot2 e y = 1 / 2 := by
  obtain ⟨x, hx, hxd, _⟩ := hM.exists_support_point e
  have h0 : (0 : Plane) ∈ M := zero_mem_of_regHex hM hsub
  have hxpos : 1 / 2 ≤ dot2 e x := hxd ▸ hge
  set s := (1 / 2 : ℝ) / dot2 e x
  have hs0 : 0 ≤ s := by positivity
  have hs1 : s ≤ 1 := (div_le_one (by linarith)).mpr hxpos
  refine ⟨(1 - s) • (0 : Plane) + s • x, hM.convex h0 hx (by linarith) hs0 (by ring), ?_⟩
  rw [smul_zero, zero_add, dot2_smul_right]; exact div_mul_cancel₀ _ (by linarith)



end C13b.ZG
