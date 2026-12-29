module

public import Extension4854.UAPure

/-!
Join rule for small pieces of the original polygon-area computation.
The last contribution of each piece points to the first vertex of the next one.
The rule keeps the old vertex and fan recursions unchanged.
-/

@[expose] public section
namespace C13b.UCheck

open checkKPolyArea

abbrev V := Int × Int × Int

private theorem buildSuffix (p : ExactPlane) (ps : List ExactPlane) (acc vs : List V)
    (h : buildVerts p ps acc = (vs, true)) (zs : List ExactPlane) :
    buildVerts p (ps ++ zs) acc = buildVerts (ps.getLastD p) zs vs.reverse := by
  induction ps generalizing p acc with
  | nil =>
    simp only [buildVerts, Prod.mk.injEq] at h
    cases h.1
    simp
  | cons x xs ih =>
    simp only [List.cons_append, List.getLastD_cons, buildVerts] at h ⊢
    by_cases hx : x.2.2 ≤ 0
    · simp [hx] at h
    by_cases hv : (exactVertNum p x).2.2 ≤ 0
    · simp [hx, hv] at h
    simp only [hx, hv, ↓reduceIte] at h ⊢
    exact ih x _ h

private theorem buildPrefix (p : ExactPlane) (ps : List ExactPlane) (acc vs : List V)
    (h : buildVerts p ps acc = (vs, true)) (extra : List V) :
    buildVerts p ps (acc ++ extra) = (extra.reverse ++ vs, true) := by
  induction ps generalizing p acc with
  | nil =>
    simp only [buildVerts, Prod.mk.injEq] at h
    cases h.1
    simp [buildVerts]
  | cons x xs ih =>
    simp only [buildVerts] at h ⊢
    by_cases hx : x.2.2 ≤ 0
    · simp [hx] at h
    by_cases hv : (exactVertNum p x).2.2 ≤ 0
    · simp [hx, hv] at h
    simp only [hx, hv, ↓reduceIte] at h ⊢
    exact ih x _ h

private theorem edgesOffset (dest : V) (xs : List V) (acc result shift : Int)
    (h : sumEdges dest xs acc = (result, true)) :
    sumEdges dest xs (shift + acc) = (shift + result, true) := by
  induction xs generalizing acc with
  | nil =>
    simp [sumEdges] at h
    rw [h]
    rfl
  | cons x xs ih =>
    cases xs with
    | nil =>
      by_cases hc : x.1 * dest.2.1 - x.2.1 * dest.1 ≤ 0
      · simp [sumEdges, hc] at h
      simp only [sumEdges, hc, ↓reduceIte, Prod.mk.injEq] at h ⊢
      exact ⟨by rw [Int.add_assoc, h.1], True.intro⟩
    | cons y ys =>
      by_cases hc : x.1 * y.2.1 - x.2.1 * y.1 ≤ 0
      · simp [sumEdges, hc] at h
      rw [sumEdges] at h ⊢
      simp only [hc, ↓reduceIte, Int.add_assoc] at h ⊢
      exact ih _ h

private theorem edgesJoin (x y z : V) (xs ys : List V) (u a b : Int)
    (h : sumEdges y (x :: xs) u = (a, true))
    (k : sumEdges z (y :: ys) 0 = (b, true)) :
    sumEdges z ((x :: xs) ++ (y :: ys)) u = (a + b, true) := by
  induction xs generalizing x u with
  | nil =>
    by_cases hc : x.1 * y.2.1 - x.2.1 * y.1 ≤ 0
    · simp [sumEdges, hc] at h
    simp only [sumEdges, hc, ↓reduceIte, Prod.mk.injEq] at h
    simp only [List.cons_append, List.nil_append]
    rw [sumEdges]
    simp only [hc, ↓reduceIte, h.1]
    have aux := edgesOffset z (y :: ys) 0 b a k
    rw [Int.add_zero] at aux
    exact aux
  | cons v vs ih =>
    by_cases hc : x.1 * v.2.1 - x.2.1 * v.1 ≤ 0
    · simp [sumEdges, hc] at h
    simp only [List.cons_append]
    rw [sumEdges] at h ⊢
    simp only [hc, ↓reduceIte] at h ⊢
    exact ih v _ h

abbrev verts (p : ExactPlane) (ps : List ExactPlane) := (buildVerts p ps []).1

/-- A segment carries its incoming and outgoing planes, its own first vertex,
    the next vertex, the number of planes and the upward-rounded area sum. -/
abbrev Segment (ps : List ExactPlane) (p q : ExactPlane) (x y : V) (n : Nat) (a : Int) : Prop :=
  ps.length = n ∧ ps.getLast? = some q ∧ (buildVerts p ps []).2 = true ∧
  (verts p ps).length = n ∧ (verts p ps).head? = some x ∧
  sumEdges y (verts p ps) 0 = (a, true)

abbrev Reads (p : ExactPlane) (ps : List ExactPlane) (i : Nat) (v : V) : Prop :=
  (verts p ps)[i]? = some v

variable {p q r : ExactPlane} {s t : List ExactPlane} {x y z : V}
    {n m : Nat} {a b : Int}

theorem Segment.pair (h : Segment s p q x y n a) :
    buildVerts p s [] = (verts p s, true) := by
  unfold verts
  rw [← h.2.2.1]

theorem Segment.hasHead (h : Segment s p q x y n a) :
    ∃ xs : List V, verts p s = x :: xs := by
  have f := h.2.2.2.2.1
  cases e : verts p s with
  | nil => simp [e] at f
  | cons u us =>
    simp [e] at f
    exact ⟨us, by rw [f]⟩

theorem Segment.chain (h : Segment s p q x y n a) (k : Segment t q r y z m b) :
    buildVerts p (s ++ t) [] = (verts p s ++ verts q t, true) := by
  have e := buildSuffix p s [] _ h.pair t
  rw [List.getLastD_eq_getLast?, h.2.1] at e
  have f := buildPrefix q t [] _ k.pair (verts p s).reverse
  rw [List.nil_append, List.reverse_reverse] at f
  exact e.trans f

theorem Segment.join (h : Segment s p q x y n a) (k : Segment t q r y z m b) :
    Segment (s ++ t) p r x z (n + m) (a + b) := by
  have f := h.chain k
  have g : verts p (s ++ t) = verts p s ++ verts q t := congrArg Prod.fst f
  refine ⟨by rw [List.length_append, h.1, k.1], ?_, congrArg Prod.snd f, ?_, ?_, ?_⟩
  · rw [List.getLast?_append, k.2.1]
    rfl
  · rw [g, List.length_append, h.2.2.2.1, k.2.2.2.1]
  · obtain ⟨xs, first⟩ := h.hasHead
    rw [g, first, List.cons_append]
    rfl
  · obtain ⟨xs, first⟩ := h.hasHead
    obtain ⟨ys, second⟩ := k.hasHead
    have ha := h.2.2.2.2.2
    have hb := k.2.2.2.2.2
    rw [first] at ha
    rw [second] at hb
    rw [g, first, second]
    exact edgesJoin x y z xs ys 0 a b ha hb

theorem Segment.left {i : Nat} {v : V}
    (h : Segment s p q x y n a) (k : Segment t q r y z m b) (u : Reads p s i v) :
    Reads p (s ++ t) i v := by
  have lt : i < (verts p s).length := (List.getElem?_eq_some_iff.mp u).choose
  have g : verts p (s ++ t) = verts p s ++ verts q t := congrArg Prod.fst (h.chain k)
  unfold Reads
  rw [g, List.getElem?_append_left lt]
  exact u

theorem Segment.right {i : Nat} {v : V}
    (h : Segment s p q x y n a) (k : Segment t q r y z m b) (u : Reads q t i v) :
    Reads p (s ++ t) (n + i) v := by
  have le : (verts p s).length ≤ n + i := by
    rw [h.2.2.2.1]
    exact Nat.le_add_right _ _
  have g : verts p (s ++ t) = verts p s ++ verts q t := congrArg Prod.fst (h.chain k)
  unfold Reads
  rw [g, List.getElem?_append_right le, h.2.2.2.1, Nat.add_sub_cancel_left]
  exact u

theorem Segment.finish {i j k N D : Nat} {u v w : V}
    (h : Segment s p p x x n a)
    (r₀ : Reads p s i u) (r₁ : Reads p s j v) (r₂ : Reads p s k w)
    (hD : 0 < D)
    (span : decide (u.1 * v.2.1 - u.2.1 * v.1 > 0 &&
                  v.1 * w.2.1 - v.2.1 * w.1 > 0 &&
                  w.1 * u.2.1 - w.2.1 * u.1 > 0) = true)
    (area : a * (D : Int) < (N : Int) * 2 * ONE) :
    checkUPolyArea i j k N D s = true := by
  cases s with
  | nil => simp [Segment] at h
  | cons p0 rest =>
    have last : (p0 :: rest).getLastD p0 = p := by
      rw [List.getLastD_eq_getLast?, h.2.1]
      rfl
    obtain ⟨xs, first⟩ := h.hasHead
    have ha := h.2.2.2.2.2
    unfold Reads at r₀ r₁ r₂
    unfold checkUPolyArea checkUPolyAreaCore
    simp only [hD, decide_true, Bool.true_and, last, h.pair, Bool.not_true,
      Bool.false_eq_true, ↓reduceIte, r₀, r₁, r₂, span]
    rw [first] at ha ⊢
    simp only [ha, Bool.true_and, area, decide_true]

end C13b.UCheck
