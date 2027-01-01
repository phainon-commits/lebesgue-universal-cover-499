import UpperFan
import Mathlib.Data.Finset.Max

/-!
# Containment in the cyclic fan

A point of the half-plane intersection maximizes its normalized evaluation on
some row. Comparing only the two neighboring rows brackets the point by two
rays. Its middle-row inequality then puts it in the corresponding triangle.
The argument includes points on the boundary and allows ties, repeated rows
and overlapping triangles. Neither a simplex decomposition nor a choice of
orientation for a non-simple polygon is assumed.

The final barycentric argument adapts the proof of C13b.volume_convexPolygon_le
in LebesgueCover.Defs, derived from Ethan Keller's MoserWorm (2026).
See LICENSE and NOTICE for its Apache-2.0 terms.
-/

open C13b UpperArea

namespace UpperPlacement
set_option autoImplicit false
set_option maxHeartbeats 800000

/-! The final row has its turn as the first middle row, across the seam. -/

private lemma finish_in {rs : List UpperArea.Line} (s : Window) (t : List UpperArea.Line)
    (hl : s.left ∈ rs) (hr : s.right ∈ rs) (hb : ∀ x ∈ t, x ∈ rs) :
    (finish s t).left ∈ rs ∧ (finish s t).right ∈ rs := by
  induction t generalizing s with
  | nil => exact ⟨hl, hr⟩
  | cons x xs ih =>
    exact ih (shift s x) hr (hb x (List.mem_cons_self))
      (fun y hy => hb y (List.mem_cons_of_mem x hy))

private lemma start_in {rs : List UpperArea.Line} (hn : 2 ≤ rs.length) :
    (start rs).left ∈ rs ∧ (start rs).right ∈ rs := by
  cases rs with
  | nil => simp at hn
  | cons x xs =>
    cases xs with
    | nil => simp at hn
    | cons y ys =>
      exact finish_in (rs := x :: y :: ys) ⟨x,y⟩ ys List.mem_cons_self
        (List.mem_cons_of_mem x List.mem_cons_self)
        (fun q hq => List.mem_cons_of_mem x (List.mem_cons_of_mem y hq))

private def touched (rs : List UpperArea.Line) (j : UpperArea.Line) (F : Set Plane) : Prop :=
  ∃ i ∈ rs, ∃ k ∈ rs, edgeCheck (meet i j) (meet j k) j.c = true ∧
    triangle (meet i j) (meet j k) ⊆ F

private lemma seek {rs : List UpperArea.Line} (s : Window) (t : List UpperArea.Line) (j : UpperArea.Line)
    (hl : s.left ∈ rs) (hr : s.right ∈ rs) (hb : ∀ x ∈ t, x ∈ rs)
    (hc : (scan s t).accepted = true) (hj : j = s.right ∨ j ∈ t) :
    j = (finish s t).right ∨ touched rs j (fan s t) := by
  induction t generalizing s with
  | nil =>
    left
    exact hj.resolve_right (List.not_mem_nil)
  | cons x xs ih =>
    obtain ⟨he, ht⟩ := accepted_cons hc
    have hx := hb x (List.mem_cons_self)
    rcases hj with hj' | hj
    · rw [hj']
      exact Or.inr ⟨s.left, hl, x, hx, he, fun _ hy => Or.inl hy⟩
    rcases ih (shift s x) hr hx (fun y hy => hb y (List.mem_cons_of_mem x hy))
        ht (List.mem_cons.mp hj) with h | ⟨a, ha, b, hb', he', hs⟩
    · exact Or.inl h
    · exact Or.inr ⟨a, ha, b, hb', he', fun _ hy => Or.inr (hs hy)⟩

private lemma cyclic_touched {rs : List UpperArea.Line} (hn : 2 ≤ rs.length) (ho : Ordered rs)
    (j : UpperArea.Line) (hj : j ∈ rs) : touched rs j (fan (start rs) rs) := by
  obtain ⟨hl,hr⟩ := start_in hn
  rcases seek (start rs) rs j hl hr (fun _ h => h) ho.1 (Or.inr hj) with he | he
  · rw [← start_eq_finish _ _ hn] at he
    subst j
    cases rs with
    | nil => simp at hn
    | cons x xs =>
      let s := start (x :: xs)
      exact ⟨s.left,hl,x,List.mem_cons_self,(accepted_cons ho.1).1,
        fun _ hy => Or.inl hy⟩
  · exact he

private lemma row_pos {rs : List UpperArea.Line} (hn : 2 ≤ rs.length) (ho : Ordered rs)
    (j : UpperArea.Line) (hj : j ∈ rs) : 0 < (j.c : ℝ) := by
  obtain ⟨_, _, _, _, hc, _⟩ := cyclic_touched hn ho j hj
  unfold edgeCheck at hc
  have h : 0 < j.c := (of_decide_eq_true hc).1
  exact_mod_cast h

/-! Determinant identities for the two bounding rays. -/

private lemma point_on {i j : UpperArea.Line} (hd : 0 < (meet i j).z) :
    dot2 (vec i) (point (meet i j)) = i.c ∧
    dot2 (vec j) (point (meet i j)) = j.c := by
  have hp : 0 < ((meet i j).z : ℝ) := by exact_mod_cast hd
  have aux (r : UpperArea.Line) :
      dot2 (vec r) (point (meet i j)) =
        ((r.a : ℝ) * (meet i j).x + r.b * (meet i j).y) / (meet i j).z := by
    simp only [dot2_apply, vec, point]
    ring
  rw [aux i, aux j, div_eq_iff hp.ne', div_eq_iff hp.ne']
  simp only [meet]
  push_cast
  constructor <;> ring

private lemma cross_meet (i j : UpperArea.Line) (z : Plane) :
    cross2 (point (meet i j)) z =
      (dot2 (vec j) z * i.c - dot2 (vec i) z * j.c) / (meet i j).z := by
  simp only [cross2_apply, dot2_apply, vec, point, meet]
  push_cast
  ring

private lemma in_sector {z u v n : Plane} {c : ℝ}
    (hc : 0 < c) (hn : dot2 n z ≤ c)
    (hu : dot2 n u = c) (hv : dot2 n v = c)
    (hd : 0 < cross2 u v) (hl : 0 ≤ cross2 u z) (hr : 0 ≤ cross2 z v) :
    z ∈ convexHull ℝ ({0,u,v} : Set Plane) := by
  let a := cross2 z v / cross2 u v
  let b := cross2 u z / cross2 u v
  have ha : 0 ≤ a := div_nonneg hr hd.le
  have hb : 0 ≤ b := div_nonneg hl hd.le
  have he : z = a • u + b • v := by
    apply Complex.ext
    · simp only [Complex.add_re, Complex.smul_re, smul_eq_mul, a, b]
      field_simp [hd.ne']
      simp only [cross2_apply]
      ring
    · simp only [Complex.add_im, Complex.smul_im, smul_eq_mul, a, b]
      field_simp [hd.ne']
      simp only [cross2_apply]
      ring
  have hs : a + b ≤ 1 := by
    rw [he, dot2_add_right, dot2_smul_right, dot2_smul_right, hu, hv] at hn
    apply le_of_mul_le_mul_right _ hc
    rw [add_mul, one_mul]
    exact hn
  have h0 : (0 : Plane) ∈ convexHull ℝ ({0,u,v} : Set Plane) :=
    subset_convexHull ℝ _ (by simp)
  have h1 : u ∈ convexHull ℝ ({0,u,v} : Set Plane) :=
    subset_convexHull ℝ _ (by simp)
  have h2 : v ∈ convexHull ℝ ({0,u,v} : Set Plane) :=
    subset_convexHull ℝ _ (by simp)
  rcases eq_or_lt_of_le (add_nonneg ha hb) with hz | hp
  · have ha0 : a = 0 := by linarith only [ha,hb,hz]
    have hb0 : b = 0 := by linarith only [ha,hb,hz]
    rw [he, ha0, hb0, zero_smul, zero_smul, add_zero]
    exact h0
  have hm : (a / (a+b)) • u + (b / (a+b)) • v ∈ convexHull ℝ ({0,u,v} : Set Plane) :=
    (convex_convexHull ℝ _) h1 h2 (div_nonneg ha hp.le) (div_nonneg hb hp.le)
      (by field_simp [hp.ne'])
  have ht := (convex_convexHull ℝ ({0,u,v} : Set Plane)) hm h0 hp.le
    (sub_nonneg.mpr hs) (by ring)
  rw [smul_add, smul_smul, smul_smul, smul_zero, add_zero,
    mul_div_cancel₀ _ hp.ne', mul_div_cancel₀ _ hp.ne', ← he] at ht
  exact ht

/-- A point in all the listed half-planes lies in the fan triangle belonging
to any maximizer of its normalized row evaluation. -/
theorem polygon_subset_fan {rs : List UpperArea.Line} (hn : 2 ≤ rs.length) (ho : Ordered rs) :
    polygon rs ⊆ fan (start rs) rs := by
  intro z hz
  have hne : rs.toFinset.Nonempty :=
    ⟨(start rs).right, List.mem_toFinset.mpr (start_in hn).2⟩
  obtain ⟨j,hj,hmax⟩ := Finset.exists_max_image rs.toFinset (score z) hne
  have hj' := List.mem_toFinset.mp hj
  obtain ⟨i,hi,k,hk,hcell,hsub⟩ := cyclic_touched hn ho j hj'
  have hpos := term_pos hcell
  unfold edgeCheck at hcell
  obtain ⟨_,hu,hv,_⟩ := of_decide_eq_true hcell
  have hci := row_pos hn ho i hi
  have hcj := row_pos hn ho j hj'
  have hck := row_pos hn ho k hk
  have hui : 0 < ((meet i j).z : ℝ) := by exact_mod_cast hu
  have hvk : 0 < ((meet j k).z : ℝ) := by exact_mod_cast hv
  have hleft : 0 ≤ cross2 (point (meet i j)) z := by
    rw [cross_meet]
    exact div_nonneg (sub_nonneg.mpr ((div_le_div_iff₀ hci hcj).mp
      (hmax i (List.mem_toFinset.mpr hi)))) hui.le
  have hright : 0 ≤ cross2 z (point (meet j k)) := by
    rw [cross2_swap, cross_meet, ← neg_div, neg_sub]
    exact div_nonneg (sub_nonneg.mpr ((div_le_div_iff₀ hck hcj).mp
      (hmax k (List.mem_toFinset.mpr hk)))) hvk.le
  rw [term_formula _ _ hu hv] at hpos
  have hd : 0 < cross2 (point (meet i j)) (point (meet j k)) := by linarith only [hpos]
  have hmid : dot2 (vec j) z ≤ j.c := mem_polygon.mp hz j hj'
  exact hsub (in_sector hcj hmid (point_on hu).2 (point_on hv).1 hd hleft hright)

end UpperPlacement

#check UpperPlacement.polygon_subset_fan
#print axioms UpperPlacement.polygon_subset_fan
