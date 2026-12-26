/-
The two-vector calculation in `mem_convex_of_wedge` adapts the fan argument in
LebesgueCover.Defs, copyright (c) 2026 G. Du and licensed under Apache 2.0.
-/

module

public import LebesgueCover.Poly499

@[expose] public section

namespace C13b

def gridAt499 (i : Fin 499) : Int × Int :=
  vertices499[i.1]'(by rw [vertices499_length]; exact i.2)

def next499 (i : Fin 499) : Fin 499 :=
  ⟨(i.1 + 1) % 499, Nat.mod_lt _ (by decide)⟩

noncomputable def vertexAt499 (i : Fin 499) : Plane :=
  point499 (gridAt499 i)

abbrev shifted499 : List (Int × Int) :=
  vertices499.tail ++ [vertices499.headD (0, 0)]

theorem shifted499_length : shifted499.length = 499 := by
  simp only [shifted499, List.length_append, List.length_tail, List.length_singleton,
    vertices499_length]

theorem shifted499_at (i : Fin 499) :
    shifted499[i.1]'(by rw [shifted499_length]; exact i.2) = gridAt499 (next499 i) := by
  have htail : vertices499.tail.length = 498 := by rw [List.length_tail, vertices499_length]
  have hiFin := i.2
  unfold shifted499
  by_cases h : i.1 < vertices499.tail.length
  · rw [List.getElem_append_left h, List.getElem_tail]
    have hmod : (i.1 + 1) % 499 = i.1 + 1 := Nat.mod_eq_of_lt (by omega)
    simp only [gridAt499, next499, hmod]
  · have hi : i.1 = 498 := by omega
    have hmod : (i.1 + 1) % 499 = 0 := by norm_num [hi]
    have hd : i.1 - vertices499.tail.length = 0 := by omega
    rw [List.getElem_append_right (by omega : vertices499.tail.length ≤ i.1)]
    simp only [hd, List.getElem_cons_zero, gridAt499, next499, hmod]
    rfl

private theorem mem_zip499 {β : Type} (f : (Int × Int) → (Int × Int) → β) (i : Fin 499) :
    f (gridAt499 i) (gridAt499 (next499 i)) ∈ List.zipWith f vertices499 shifted499 := by
  have hi : i.1 < (List.zipWith f vertices499 shifted499).length := by
    rw [List.length_zipWith, vertices499_length, shifted499_length, min_self]
    exact i.2
  refine List.mem_iff_getElem.mpr ⟨i.1, hi, ?_⟩
  rw [List.getElem_zipWith]
  exact congrArg (f (gridAt499 i)) (shifted499_at i)

theorem edgeGridMem499 (i : Fin 499) :
    edgePlane499 (gridAt499 i) (gridAt499 (next499 i)) ∈ planes499 := by
  rw [planes499_from_vertices]
  exact mem_zip499 edgePlane499 i

private def gridCross (a b : Int × Int) : Int := a.1 * b.2 - a.2 * b.1

private theorem gridCross_pos499 :
    (List.zipWith gridCross vertices499 shifted499).all (fun z => decide (0 < z)) = true := by
  decide +kernel

private theorem point499_cross_pos {a b : Int × Int} (h : 0 < gridCross a b) :
    0 < cross2 (point499 a) (point499 b) := by
  have hg : (0 : ℝ) < (gridDen499 : ℝ) := by norm_num [gridDen499]
  have hformula : cross2 (point499 a) (point499 b) =
      (gridCross a b : ℝ) / ((gridDen499 : ℝ) * (gridDen499 : ℝ)) := by
    simp only [point499, cross2_apply, div_mul_div_comm, gridCross, Int.cast_sub,
      Int.cast_mul, ← sub_div]
  rw [hformula]
  exact div_pos (by exact_mod_cast h) (mul_pos hg hg)

theorem crossPos499 (i : Fin 499) : 0 < cross2 (vertexAt499 i) (vertexAt499 (next499 i)) :=
  point499_cross_pos
    (of_decide_eq_true (List.all_eq_true.mp gridCross_pos499 _ (mem_zip499 gridCross i)))

private theorem zero_mem_of_pos_cross {K : Set Plane} (hK : Convex ℝ K) {a b c : Plane}
    (ha : a ∈ K) (hb : b ∈ K) (hc : c ∈ K)
    (hab : 0 < cross2 a b) (hbc : 0 < cross2 b c) (hca : 0 < cross2 c a) :
    (0 : Plane) ∈ K := by
  let x := cross2 b c
  let y := cross2 c a
  let z := cross2 a b
  let s := x + y + z
  have hxy : 0 < x + y := add_pos hbc hca
  have hs : 0 < s := add_pos hxy hab
  have hmid : (x / (x + y)) • a + (y / (x + y)) • b ∈ K :=
    hK ha hb (div_nonneg hbc.le hxy.le) (div_nonneg hca.le hxy.le) (by field_simp [hxy.ne'])
  have hmem := hK hmid hc (div_nonneg hxy.le hs.le) (div_nonneg hab.le hs.le)
    (by field_simp [hs.ne']; rfl : (x + y) / s + z / s = 1)
  have hzero : ((x + y) / s) • ((x / (x + y)) • a + (y / (x + y)) • b) +
      (z / s) • c = (0 : Plane) := by
    apply Complex.ext
    · simp only [Complex.add_re, Complex.smul_re, smul_eq_mul, Complex.zero_re]
      field_simp [hxy.ne', hs.ne']
      dsimp only [x, y, z, cross2_apply]
      ring
    · simp only [Complex.add_im, Complex.smul_im, smul_eq_mul, Complex.zero_im]
      field_simp [hxy.ne', hs.ne']
      dsimp only [x, y, z, cross2_apply]
      ring
  rwa [hzero] at hmem

private theorem mem_convex_of_wedge {K : Set Plane} (hK : Convex ℝ K) {a b p : Plane}
    (h0 : (0 : Plane) ∈ K) (ha : a ∈ K) (hb : b ∈ K)
    (hcross : 0 < cross2 a b) (haSide : 0 ≤ cross2 a p) (hbSide : cross2 b p ≤ 0)
    (hedge : 0 ≤ cross2 (b - a) (p - a)) : p ∈ K := by
  let d := cross2 a b
  let s := cross2 p b / d
  let t := cross2 a p / d
  have hd : d ≠ 0 := hcross.ne'
  have hs : 0 ≤ s := div_nonneg (by rw [cross2_swap]; linarith only [hbSide]) hcross.le
  have ht : 0 ≤ t := div_nonneg haSide hcross.le
  have hpeq : p = s • a + t • b := by
    apply Complex.ext
    · simp only [Complex.add_re, Complex.smul_re, smul_eq_mul, s, t]
      rw [div_mul_eq_mul_div₀, div_mul_eq_mul_div₀, ← add_div, eq_div_iff hd]
      dsimp only [d, cross2_apply]
      ring
    · simp only [Complex.add_im, Complex.smul_im, smul_eq_mul, s, t]
      rw [div_mul_eq_mul_div₀, div_mul_eq_mul_div₀, ← add_div, eq_div_iff hd]
      dsimp only [d, cross2_apply]
      ring
  have hside : cross2 (b - a) (p - a) = (1 - s - t) * d := by
    rw [hpeq]
    simp only [cross2_apply, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
      Complex.smul_re, Complex.smul_im, smul_eq_mul, d]
    ring
  have hst : s + t ≤ 1 := by
    rw [hside] at hedge
    have h := nonneg_of_mul_nonneg_left hedge hcross
    linarith only [h]
  by_cases hz : s + t = 0
  · have hs0 : s = 0 := by linarith only [hs, ht, hz]
    have ht0 : t = 0 := by linarith only [hs, ht, hz]
    rw [hpeq, hs0, ht0, zero_smul, zero_smul, add_zero]
    exact h0
  · have hsp : 0 < s + t := lt_of_le_of_ne (add_nonneg hs ht) (Ne.symm hz)
    have hmid : (s / (s + t)) • a + (t / (s + t)) • b ∈ K :=
      hK ha hb (div_nonneg hs hsp.le) (div_nonneg ht hsp.le) (by field_simp [hsp.ne'])
    have hcomb := hK hmid h0 hsp.le (sub_nonneg.mpr hst)
      (by ring : (s + t) + (1 - (s + t)) = 1)
    rwa [smul_add, smul_smul, smul_smul, smul_zero, add_zero,
      mul_div_cancel₀ _ hsp.ne', mul_div_cancel₀ _ hsp.ne', ← hpeq] at hcomb

def hull499 : Set Plane := convexHull ℝ (point499 '' {v | v ∈ vertices499})

theorem vertexAt499_mem_hull (i : Fin 499) : vertexAt499 i ∈ hull499 :=
  subset_convexHull ℝ _ ⟨gridAt499 i, List.getElem_mem _, rfl⟩

private theorem vertexSpan499 :
    0 < cross2 (vertexAt499 0) (vertexAt499 79) ∧
    0 < cross2 (vertexAt499 79) (vertexAt499 346) ∧
    0 < cross2 (vertexAt499 346) (vertexAt499 0) :=
  ⟨point499_cross_pos (by decide +kernel), point499_cross_pos (by decide +kernel),
    point499_cross_pos (by decide +kernel)⟩

theorem origin499_mem_hull : (0 : Plane) ∈ hull499 :=
  zero_mem_of_pos_cross (convex_convexHull ℝ _) (vertexAt499_mem_hull 0) (vertexAt499_mem_hull 79)
    (vertexAt499_mem_hull 346) vertexSpan499.1 vertexSpan499.2.1 vertexSpan499.2.2

def triangle499 (i : Fin 499) : Set Plane :=
  convexHull ℝ ({0, vertexAt499 i, vertexAt499 (next499 i)} : Set Plane)

theorem exactPolySet_subset_star499 : exactPolySet planes499 ⊆ ⋃ i : Fin 499, triangle499 i := by
  intro p hp
  obtain ⟨hpos, hneg⟩ := span_of_three_pos_cross vertexSpan499.1 vertexSpan499.2.1 vertexSpan499.2.2 p
  have hpos' : ∃ i : Fin 499, 0 ≤ cross2 (vertexAt499 i) p := by
    rcases hpos with h | h | h
    · exact ⟨0, h⟩
    · exact ⟨79, h⟩
    · exact ⟨346, h⟩
  have hneg' : ∃ i : Fin 499, cross2 (vertexAt499 i) p ≤ 0 := by
    rcases hneg with h | h | h
    · exact ⟨0, h⟩
    · exact ⟨79, h⟩
    · exact ⟨346, h⟩
  obtain ⟨i, hai, hbi⟩ := exists_cyclic_nonneg_nonpos (by decide : 0 < 499)
    (fun i => cross2 (vertexAt499 i) p) hpos' hneg'
  apply Set.mem_iUnion.mpr
  refine ⟨i, mem_convex_of_wedge (convex_convexHull ℝ _) (subset_convexHull ℝ _ (by simp))
    (subset_convexHull ℝ _ (by simp)) (subset_convexHull ℝ _ (by simp))
    (crossPos499 i) hai hbi ?_⟩
  exact (mem_exactPlaneSet_edgePlane499 _ _ p).mp (hp _ (edgeGridMem499 i))

theorem triangle499_subset_hull (i : Fin 499) : triangle499 i ⊆ hull499 := by
  apply convexHull_min _ (convex_convexHull ℝ _)
  intro p hp
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
  rcases hp with rfl | rfl | rfl
  · exact origin499_mem_hull
  · exact vertexAt499_mem_hull i
  · exact vertexAt499_mem_hull (next499 i)

end C13b
