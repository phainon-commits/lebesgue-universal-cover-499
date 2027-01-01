import UpperGArithmetic

/-!
# All 22 G rows are outward roundings

The integer tests in UpperGArithmetic check the cosine brackets and signed
coordinate errors. This module proves their real interpretation. All uses of
the circle root and of the height D(a) concern the exact construction.
-/

open C13b
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace UpperPlacement

theorem r_fine :
    866025403784438646763723170752 / 1000000000000000000000000000000 ≤ Real.sqrt 3 / 2 ∧
    Real.sqrt 3 / 2 ≤ 866025403784438646763723170753 / 1000000000000000000000000000000 := by
  have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  have hp := Real.sqrt_nonneg (3 : ℝ)
  constructor <;> nlinarith only [hs,hp]

theorem height_fine (n U : Plane) : Da (actual n U) ≤ 142418784879285854006256948566 / 1000000000000000000000000000000 := by
  let a := (actual n U).a
  have ha : 0.125310885334202342200325408937 ≤ a ∧
      a ≤ 0.125310885334202342200325408938 := by norm_num [a,actual]
  let x := 3 / 4 + Real.sqrt 3 / 2 * a
  have h0 : 0.858522410070138074403906488488 ≤ x := by
    have h := mul_le_mul r_fine.1 ha.1 (by norm_num) (by linarith only [root3.1])
    unfold x
    linarith only [h]
  have h1 : x ≤ 0.86 := by
    have h := mul_le_mul r_fine.2 ha.2 (by linarith only [ha.1]) (by norm_num)
    unfold x
    linarith only [h]
  have hrad : 0 ≤ 1 - x ^ 2 := by nlinarith only [h0,h1]
  have hrt : Real.sqrt (1 - x ^ 2) ≤ 0.512776044104404006287955829473 := by
    apply le_of_sq_le_sq _ (by norm_num)
    rw [Real.sq_sqrt hrad]
    nlinarith only [h0]
  change (a - Real.sqrt 3 / 2) / 2 + Real.sqrt (1 - x ^ 2) ≤ _
  linarith only [ha.2,r_fine.1,hrt]

/-- Directed products bound each component. The last check bounds the
support together with both nonnegative coordinate errors. -/
theorem outward_of_interval {P : Params} {x z c₀ c₁ r₀ r₁ d : ℝ} {q : Facet}
    (hx : 0 ≤ x) (hc : 0 ≤ c₀) (hr : 0 ≤ r₀)
    (hco : c₀ ≤ co x) (hco' : co x ≤ c₁)
    (hrl : r₀ ≤ Real.sqrt 3 / 2) (hru : Real.sqrt 3 / 2 ≤ r₁)
    (hd : Da P ≤ d)
    (ha : q.n.re ≤ -c₁ / 2 + r₀ * x)
    (hb : q.n.im ≤ r₀ * c₀ + x / 2)
    (h : 1 - c₀ / 2 + x * (d - z) + (-c₀ / 2 + r₁ * x) +
      (r₁ * c₁ + x / 2) ≤ q.n.re + q.n.im + q.h) :
    Outward (cut P x z) q := by
  have nx : (cut P x z).n.re = -(co x) / 2 + Real.sqrt 3 / 2 * x := by
    simp only [cut,normal,w,k,Complex.add_re,Complex.smul_re,smul_eq_mul]
    ring
  have ny : (cut P x z).n.im = Real.sqrt 3 / 2 * co x + x / 2 := by
    simp only [cut,normal,w,k,Complex.add_im,Complex.smul_im,smul_eq_mul]
    ring
  have nh : (cut P x z).h = 1 - co x / 2 + x * (Da P - z) := by
    simp only [cut,L,dot2_add_right,dot2_smul_right,normal_w,normal_k]
    ring
  have hx0 : q.n.re ≤ -(co x) / 2 + Real.sqrt 3 / 2 * x :=
    ha.trans (add_le_add (by linarith only [hco']) (mul_le_mul_of_nonneg_right hrl hx))
  have hy0 : q.n.im ≤ Real.sqrt 3 / 2 * co x + x / 2 :=
    hb.trans (add_le_add (mul_le_mul hrl hco hc (hr.trans hrl)) le_rfl)
  rw [Outward,nx,ny,nh,abs_of_nonpos (sub_nonpos.mpr hx0),abs_of_nonpos (sub_nonpos.mpr hy0)]
  have hxp := mul_le_mul_of_nonneg_right hru hx
  have hyp := mul_le_mul hru hco' (hc.trans hco) ((hr.trans hrl).trans hru)
  have hdp := mul_le_mul_of_nonneg_left (sub_le_sub hd (le_refl z)) hx
  linarith only [h,hco,hxp,hyp,hdp]

theorem grid_sound {x z t : Int} {r : UpperArea.Line} (n U : Plane)
    (h : gridCheck x z t r = true) :
    Outward (cut (actual n U) ((x : ℝ) / 1000000000000000000000000000000) ((z : ℝ) / 1000000000000000000000000000000)) (row r) := by
  unfold gridCheck at h
  obtain ⟨hx,ht,hl,hu,ha,hb,hc⟩ := of_decide_eq_true h
  have hx' : (0 : ℝ) ≤ x := by exact_mod_cast hx
  have ht' : (0 : ℝ) ≤ t := by exact_mod_cast ht
  have hl' : ((t : ℝ) / 1000000000000000000000000000000) ^ 2 ≤ 1 - ((x : ℝ) / 1000000000000000000000000000000) ^ 2 := by
    rw [le_sub_iff_add_le, div_pow, div_pow, ← add_div, div_le_one (by norm_num)]
    exact_mod_cast hl
  have hu' : 1 - ((x : ℝ) / 1000000000000000000000000000000) ^ 2 ≤ (((t : ℝ) + 1) / 1000000000000000000000000000000) ^ 2 := by
    rw [sub_le_iff_le_add, div_pow, div_pow, ← add_div, le_div_iff₀ (by norm_num), one_mul]
    exact_mod_cast hu
  have hrad := (sq_nonneg _).trans hl'
  have hlo : (t : ℝ) / 1000000000000000000000000000000 ≤ co ((x : ℝ) / 1000000000000000000000000000000) := by
    unfold co
    apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
    rw [Real.sq_sqrt hrad]
    exact hl'
  have hhi : co ((x : ℝ) / 1000000000000000000000000000000) ≤ ((t : ℝ) + 1) / 1000000000000000000000000000000 := by
    unfold co
    apply le_of_sq_le_sq _ (div_nonneg (add_nonneg ht' zero_le_one) (by norm_num))
    rw [Real.sq_sqrt hrad]
    exact hu'
  have ha' : (r.a : ℝ) * 20000000000000000000000000000000000 ≤
      -((t : ℝ) + 1) * 1000000000000000000000000000000 + 2 * 866025403784438646763723170752 * (x : ℝ) := by exact_mod_cast ha
  have hb' : (r.b : ℝ) * 20000000000000000000000000000000000 ≤
      2 * 866025403784438646763723170752 * (t : ℝ) + (x : ℝ) * 1000000000000000000000000000000 := by exact_mod_cast hb
  have hc' :
      2 * (1000000000000000000000000000000 : ℝ) ^ 2 - (t : ℝ) * 1000000000000000000000000000000 + 2 * (x : ℝ) * (142418784879285854006256948566 - (z : ℝ)) +
        (-(t : ℝ) * 1000000000000000000000000000000 + 2 * 866025403784438646763723170753 * (x : ℝ)) +
        (2 * 866025403784438646763723170753 * ((t : ℝ) + 1) + (x : ℝ) * 1000000000000000000000000000000) ≤
        ((r.a : ℝ) + r.b + r.c) * 20000000000000000000000000000000000 := by exact_mod_cast hc
  have hden : (0 : ℝ) ≤ 2 * 1000000000000000000000000000000 ^ 2 := by norm_num
  refine outward_of_interval (div_nonneg hx' (by norm_num)) (div_nonneg ht' (by norm_num))
    (by norm_num) hlo hhi r_fine.1 r_fine.2 (height_fine n U) ?_ ?_ ?_
  · rw [← sub_nonneg]
    refine (div_nonneg (sub_nonneg.mpr ha') hden).trans ?_
    simp only [row]
    exact le_of_eq (by ring)
  · rw [← sub_nonneg]
    refine (div_nonneg (sub_nonneg.mpr hb') hden).trans ?_
    simp only [row]
    exact le_of_eq (by ring)
  · rw [← sub_nonneg]
    refine (div_nonneg (sub_nonneg.mpr hc') hden).trans ?_
    simp only [row]
    exact le_of_eq (by ring)

theorem g_outward (n U : Plane) (i : Fin 22) :
    Outward (target (actual n U) i) (row (gRow i)) := by
  have hx : ell i = (((index i : Int) * 500000000000000000000000000 : Int) : ℝ) /
      1000000000000000000000000000000 := by
    unfold ell
    push_cast
    ring
  have hz : loss i = (((price i : Int) * 10000000000000000000000 : Int) : ℝ) /
      1000000000000000000000000000000 := by
    unfold loss
    push_cast
    ring
  rw [target,hx,hz]
  exact grid_sound n U (gTests i)

def gRetained (q : Facet) : Prop :=
  ∃ i : Fin 22, i.val < 21 ∧ q = row (gRow i)

/-- Rounding still required on rows outside the new G family. -/
def Remaining (P : Params) (kept rows : Set Facet) : Prop :=
  ∀ q ∈ rows, ¬ gRetained q → ∃ p ∈ augmented P kept, Outward p q

theorem complete_rounding {n U : Plane} {kept rows : Set Facet}
    (h : Remaining (actual n U) kept rows) : Rounding (actual n U) kept rows := by
  intro q hq
  by_cases hg : gRetained q
  · obtain ⟨i,_,rfl⟩ := hg
    exact ⟨target (actual n U) i, Or.inr (Or.inr (Or.inr ⟨i,rfl⟩)), g_outward n U i⟩
  · exact h q hq hg

end UpperPlacement

#check UpperPlacement.g_outward
#check UpperPlacement.complete_rounding
#print axioms UpperPlacement.g_outward
#print axioms UpperPlacement.complete_rounding
