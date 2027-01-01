import UpperAreaBridge

/-!
# Reduction to the two integer endpoint rows

The two actual long rows occur in both tables. Their first components
rule out every new G direction as their rounding witness. Consequently
those two rows are already available before the G transfer. At the exact
value of a, their slopes and offsets allow the two rational comparison
points used by the 44 tests. No equation for the unknown n or U is needed
in this implication.
-/

open C13b UpperArea MeasureTheory
open scoped ENNReal

set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace UpperPlacement

noncomputable def actual (n U : Plane) : Params :=
  ⟨0.125310885334202342200325408937543146313652273124842738957858, n, U⟩

def oldI : UpperArea.Line :=
  ⟨-38460356452653633134157462,92312401305701196914947988,52035008682619803394525781⟩

def newI : UpperArea.Line :=
  ⟨-38884390443977507251585491,92140109506122851777431017,51967195144614461896017867⟩

theorem root3 : 1.732050807568 ≤ Real.sqrt 3 ∧ Real.sqrt 3 ≤ 1.732050807570 := by
  have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  have hp := Real.sqrt_nonneg (3 : ℝ)
  constructor <;> nlinarith only [hs,hp]

theorem actual_height (n U : Plane) : 0.14241878 ≤ Da (actual n U) := by
  let a := (actual n U).a
  have ha : 0.125310885334 ≤ a ∧ a ≤ 0.125310885335 := by norm_num [a,actual]
  have hl : 0 ≤ a := by linarith only [ha.1]
  have hr : Real.sqrt 3 / 2 ≤ 0.866025403785 := by linarith only [root3.2]
  have hr0 : 0 ≤ Real.sqrt 3 / 2 := by linarith only [root3.1]
  let x := 3 / 4 + Real.sqrt 3 / 2 * a
  have h0 : 0 ≤ x := add_nonneg (by norm_num) (mul_nonneg hr0 hl)
  have h1 : x ≤ 0.858522411 := by
    have h := mul_le_mul hr ha.2 hl (by norm_num)
    unfold x
    linarith only [h]
  have h2 : 0.512776041 ^ 2 ≤ 1 - x ^ 2 := by nlinarith only [h0,h1]
  have h3 : 0.512776041 ≤ Real.sqrt (1 - x ^ 2) := by
    apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
    rw [Real.sq_sqrt (le_trans (sq_nonneg _) h2)]
    exact h2
  change 0.14241878 ≤ (a - Real.sqrt 3 / 2) / 2 + Real.sqrt (1 - x ^ 2)
  linarith only [ha.1,hr,h3]

/-- All offsets checked at the lower bound on D(a) remain valid at D(a). -/
theorem offset_mono {P : Params} (hh : 0.14241878 ≤ Da P)
    {r : Facet} {s t : ℕ} (hs : Steeper r.n)
    (h : r.h ≤ ((s : ℝ) / 100000000 - 1 / 2) * dot2 r.n w +
      (0.14241878 + (t : ℝ) / 100000000) * dot2 r.n k) :
    r.h ≤ dot2 r.n (apex P s t) := by
  refine h.trans ?_
  calc
    _ ≤ ((s : ℝ) / 100000000 - 1 / 2) * dot2 r.n w +
        (Da P + (t : ℝ) / 100000000) * dot2 r.n k :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_right (add_le_add hh le_rfl) hs.1.le)
    _ = _ := by
      simp only [apex,L,dot2_add_right,dot2_smul_right]
      ring

theorem old_data {P : Params} (hh : 0.14241878 ≤ Da P) :
    Steeper (row oldI).n ∧ (row oldI).h ≤ dot2 (row oldI).n (apex P 99661410 7420280) := by
  have hs : Steeper (row oldI).n := by
    constructor <;> norm_num [row, oldI, dot2_apply, w, k] <;> linarith only [root3.1,root3.2]
  refine ⟨hs, offset_mono hh hs ?_⟩
  norm_num [row, oldI, dot2_apply, w, k] <;> linarith only [root3.1,root3.2]

theorem new_data {P : Params} (hh : 0.14241878 ≤ Da P) :
    Steeper (row newI).n ∧ (row newI).h ≤ dot2 (row newI).n (apex P 99674199 7311478) := by
  have hs : Steeper (row newI).n := by
    constructor <;> norm_num [row, newI, dot2_apply, w, k] <;> linarith only [root3.1,root3.2]
  refine ⟨hs, offset_mono hh hs ?_⟩
  norm_num [row, newI, dot2_apply, w, k] <;> linarith only [root3.1,root3.2]

theorem price_upper : ∀ i : Fin 22, price i ≤ 1000000 := by decide +kernel

theorem target_bounds {P : Params} (hh : 0.14241878 ≤ Da P) (i : Fin 22) :
    (target P i).n.re ≤ -0.408 ∧ 0.511 < (target P i).h := by
  obtain ⟨hl,hu⟩ := ell_bounds i
  have hp : 0 ≤ ell i := by linarith only [hl]
  have he : 0 ≤ 1 - ell i ^ 2 := by nlinarith only [hp,hu]
  have hs : co (ell i) ^ 2 = 1 - ell i ^ 2 := Real.sq_sqrt he
  have h0 : 0 ≤ co (ell i) := Real.sqrt_nonneg _
  have hm : 0.99 ≤ co (ell i) := by nlinarith only [hs,h0,hp,hu]
  have h1 : co (ell i) ≤ 1 := by nlinarith only [hs,h0,sq_nonneg (ell i)]
  constructor
  · have hr : Real.sqrt 3 / 2 ≤ 0.87 := by linarith only [root3.2]
    have hy := mul_le_mul hu hr (by linarith only [root3.1]) (by norm_num)
    change (normal (ell i)).re ≤ -0.408
    simp only [normal, w, k, Complex.add_re, Complex.smul_re, smul_eq_mul]
    linarith only [hm,hy]
  · have hz : loss i ≤ 0.01 := by
      have h : (price i : ℝ) ≤ 1000000 := by exact_mod_cast price_upper i
      unfold loss
      linarith only [h]
    have h2 : 0.132 ≤ Da P - loss i := by linarith only [hh,hz]
    have h3 := mul_le_mul hl h2 (by norm_num) hp
    change 0.511 < dot2 (normal (ell i)) (L (Da P)) + (1 - ell i * loss i)
    rw [L, dot2_add_right, dot2_smul_right, dot2_smul_right, normal_w, normal_k]
    nlinarith only [h1,h3]

/-- The component error alone exceeds the entire available offset slack. -/
theorem no_circular_use {P : Params} (hh : 0.14241878 ≤ Da P)
    (i : Fin 22) {q : Facet} (hx : -0.39 ≤ q.n.re) (hy : q.h ≤ 0.521) :
    ¬ Outward (target P i) q := by
  intro ho
  unfold Outward at ho
  obtain ⟨hl,hu⟩ := target_bounds hh i
  linarith only [ho, hl, hu, hx, hy, le_abs_self (q.n.re - (target P i).n.re),
    abs_nonneg (q.n.im - (target P i).n.im)]

theorem early_row {P : Params} {kept rows : Set Facet} {K : Set Plane}
    (hh : 0.14241878 ≤ Da P) (hK : IsOrbiform K) (seed : Seed P kept K)
    (hr : Rounding P kept rows) {q : Facet} (hq : q ∈ rows)
    (hx : -0.39 ≤ q.n.re) (hy : q.h ≤ 0.521) : q.holds K := by
  obtain ⟨p, hp, ho⟩ := hr q hq
  have hs : p.holds K := by
    rcases hp with hp | rfl | rfl | ⟨i,rfl⟩
    · exact seed.previous p hp
    · exact seed.old
    · exact complete_tip hK seed.old seed.tip
    · exact False.elim (no_circular_use hh i hx hy ho)
  apply (holds_iff hK _).mpr
  intro z hz
  exact outward_admits seed.bounds hz ho ((holds_iff hK _).mp hs z hz)

theorem static_from_height {P : Params} {K : Set Plane} (hK : IsOrbiform K)
    (hh : 0.14241878 ≤ Da P) {c : ℝ} (h : L c ∈ K) (h' : c ≤ 0.1344) :
    (cut P 0.082 0.00801878).holds K := by
  apply (holds_iff hK _).mpr
  intro z hz
  have hd : ‖z - L c‖ ≤ 1 := by simpa only [dist_eq_norm] using hK.2.1 z hz (L c) h
  have hu : ‖normal 0.082‖ = 1 := normal_unit (by norm_num)
  have hm := (dot2_le_norm_of_unit hu (z - L c)).trans hd
  rw [dot2_sub_right] at hm
  change dot2 (normal 0.082) z ≤
    dot2 (normal 0.082) (L (Da P)) + (1 - 0.082 * 0.00801878)
  simp only [L, dot2_add_right, dot2_smul_right, normal_k] at hm ⊢
  linarith only [hm, hh, h']

theorem fixed_common {P : Params} {K : Set Plane} {kept rows : Set Facet}
    (hh : 0.14241878 ≤ Da P) (hK : IsOrbiform K) (seed : Seed P kept K)
    (hr : Rounding P kept rows) (h0 : row oldI ∈ rows) (h1 : row newI ∈ rows) :
    ∀ r ∈ augmented P kept, r.holds K := by
  have ho := early_row hh hK seed hr h0 (by norm_num [row,oldI]) (by norm_num [row,oldI])
  have hn := early_row hh hK seed hr h1 (by norm_num [row,newI]) (by norm_num [row,newI])
  have static_case (hq : (cut P 0.082 0.00801878).holds K) (i : Fin 22) :
      (target P i).holds K := by
    obtain ⟨hs, hx⟩ := old_data hh
    refine transfer hK (by norm_num) (by norm_num) hs ho hq hx ?_ i (vertexTests i).1
    have hl : 0.996632329 ≤ co 0.082 := by
      unfold co
      apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
      rw [Real.sq_sqrt (by norm_num)]
      norm_num
    linarith only [hl]
  rintro r (hr' | rfl | rfl | ⟨i,rfl⟩)
  · exact seed.previous r hr'
  · exact seed.old
  · exact complete_tip hK seed.old seed.tip
  · rcases seed.branch with ⟨c,h,hle⟩ | h | h | h
    · exact static_case (static_from_height hK hh h hle) i
    · exact static_case h i
    · obtain ⟨hs,hx⟩ := new_data hh
      refine transfer hK (by norm_num) le_rfl hs hn h hx ?_ i (vertexTests i).2
      have hl : 0.995986822 ≤ co 0.0895 := by
        unfold co
        apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
        rw [Real.sq_sqrt (by norm_num)]
        norm_num
      linarith only [hl]
    · exact h i

theorem fixed_bound {n U : Plane} {kept rows : Set Facet} {b : ℝ}
    (hp : Placement (actual n U) kept) (hr : Rounding (actual n U) kept rows)
    (h0 : row oldI ∈ rows) (h1 : row newI ∈ rows)
    (ha : volume (poly rows) < ENNReal.ofReal b) : sInf Areas < ENNReal.ofReal b := by
  have h : ∀ M : Set Plane, IsOrbiform M →
      ∃ g : Plane ≃ᵢ Plane, ∀ q ∈ rows, q.holds (g '' M) := by
    intro M hM
    obtain ⟨g, seed⟩ := hp M (width_of_orbiform hM)
    have hK := hM.image_isometry g
    have hall := fixed_common (actual_height n U) hK seed hr h0 h1
    refine ⟨g, ?_⟩
    intro q hq
    obtain ⟨p,hp',ho⟩ := hr q hq
    apply (holds_iff hK _).mpr
    intro z hz
    exact outward_admits seed.bounds hz ho ((holds_iff hK _).mp (hall p hp') z hz)
  refine lt_of_le_of_lt ?_ ha
  exact csInf_le (OrderBot.bddBelow _) ⟨poly rows, convex_poly rows, cover_of_rows h, rfl⟩

end UpperPlacement

#check UpperPlacement.fixed_bound
#print axioms UpperPlacement.actual_height
#print axioms UpperPlacement.old_data
#print axioms UpperPlacement.new_data
#print axioms UpperPlacement.no_circular_use
#print axioms UpperPlacement.fixed_bound
