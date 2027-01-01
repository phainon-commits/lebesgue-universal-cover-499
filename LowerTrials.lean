import Lower838850

/-!
# Admissibility of a 24-test family

For n odd the chords of the regular n-gon of circumradius
1/(2 cos (π/(2n))) have length at most one. We take its unit ball hull,
which contains the vertices and the short unit arcs of the construction.
For the 18 other tests it suffices to check integer squared distances.
This file does not contain the trial point lists or the search trees.
-/

open Set MeasureTheory
open scoped ENNReal

namespace C13b.LowerTrials

open C13b.LowerPieces27 C13b.Lower838850

def disk : Set Plane := {p | ‖p‖ ≤ 1 / 2}

theorem disk_diameter : HasUnitDiameter disk := by
  intro p hp q hq
  change ‖p‖ ≤ 1 / 2 at hp
  change ‖q‖ ≤ 1 / 2 at hq
  rw [dist_eq_norm]
  exact (norm_sub_le p q).trans (by linarith)

/-- A half step for n = 2k + 3. -/
noncomputable def gap (k : ℕ) : ℝ := Real.pi / (4 * (k : ℝ) + 6)

theorem gap_pos (k : ℕ) : 0 < gap k :=
  div_pos Real.pi_pos (by positivity)

theorem gap_scale (k : ℕ) : gap k * (4 * (k : ℝ) + 6) = Real.pi :=
  div_mul_cancel₀ _ (by positivity)

theorem gap_cos_pos (k : ℕ) : 0 < Real.cos (gap k) := by
  have hd := gap_pos k
  have hp := gap_scale k
  have ht : 0 ≤ (k : ℝ) * gap k := by positivity
  apply Real.cos_pos_of_mem_Ioo
  constructor <;> linarith only [hd, hp, ht]

/-- Either the direct or the complementary angular separation is at most
    π - 2δ. The missing antipodal point is essential. -/
theorem ordered_angle (k a b : ℕ) (hab : a ≤ b) (hb : b < 2 * k + 3) :
    -Real.cos (2 * gap k) ≤
      Real.cos (4 * (b : ℝ) * gap k - 4 * (a : ℝ) * gap k) := by
  have hd := gap_pos k
  have hp := gap_scale k
  have htop : Real.pi - 2 * gap k ≤ Real.pi := by linarith only [hd]
  by_cases hs : b ≤ a + k + 1
  · have hu : (b : ℝ) * gap k ≤ ((a : ℝ) + (k : ℝ) + 1) * gap k :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hs) hd.le
    have hl : (a : ℝ) * gap k ≤ (b : ℝ) * gap k :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hab) hd.le
    have lo : 0 ≤ 4 * (b : ℝ) * gap k - 4 * (a : ℝ) * gap k := by linarith only [hl]
    have hi : 4 * (b : ℝ) * gap k - 4 * (a : ℝ) * gap k ≤ Real.pi - 2 * gap k := by
      linarith only [hp, hu]
    have hc := Real.cos_le_cos_of_nonneg_of_le_pi lo htop hi
    rw [Real.cos_pi_sub] at hc
    exact hc
  · have big : a + k + 2 ≤ b := Nat.succ_le_of_lt (lt_of_not_ge hs)
    have small : b ≤ 2 * k + 2 := Nat.le_of_lt_succ hb
    have hu : (b : ℝ) * gap k ≤ (2 * (k : ℝ) + 2) * gap k :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast small) hd.le
    have hl : ((a : ℝ) + (k : ℝ) + 2) * gap k ≤ (b : ℝ) * gap k :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast big) hd.le
    have ha : 0 ≤ (a : ℝ) * gap k := by positivity
    have lo : 0 ≤ 2 * Real.pi - (4 * (b : ℝ) * gap k - 4 * (a : ℝ) * gap k) := by
      linarith only [hp, hu, ha, hd]
    have hi : 2 * Real.pi - (4 * (b : ℝ) * gap k - 4 * (a : ℝ) * gap k) ≤
        Real.pi - 2 * gap k := by
      linarith only [hp, hl]
    have hc := Real.cos_le_cos_of_nonneg_of_le_pi lo htop hi
    rw [Real.cos_pi_sub, Real.cos_two_pi_sub] at hc
    exact hc

theorem chord {s t d : ℝ} (hc : 0 < Real.cos d)
    (h : -Real.cos (2 * d) ≤ Real.cos (s - t)) :
    dist ((2 * Real.cos d)⁻¹ • unitVec s) ((2 * Real.cos d)⁻¹ • unitVec t) ≤ 1 := by
  have hd : 0 < 2 * Real.cos d := by positivity
  have he : dot2 (unitVec s) (unitVec t) = Real.cos (s - t) := by
    simp only [dot2_apply, unitVec_re, unitVec_im, Real.cos_sub]
  have hs : ‖unitVec s - unitVec t‖ ^ 2 ≤ (2 * Real.cos d) ^ 2 := by
    rw [norm_sub_sq_dot2, norm_unitVec, norm_unitVec, he]
    rw [Real.cos_two_mul] at h
    linarith only [h]
  have hn : ‖unitVec s - unitVec t‖ ≤ 2 * Real.cos d := by
    nlinarith [norm_nonneg (unitVec s - unitVec t)]
  rw [dist_eq_norm, ← smul_sub, norm_smul, Real.norm_of_nonneg (inv_pos.mpr hd).le]
  exact (mul_le_mul_of_nonneg_left hn (inv_pos.mpr hd).le).trans_eq (inv_mul_cancel₀ hd.ne')

noncomputable def vertex (k : ℕ) (i : Fin (2 * k + 3)) : Plane :=
  (2 * Real.cos (gap k))⁻¹ • unitVec (4 * (i.val : ℝ) * gap k)

theorem vertices_diameter (k : ℕ) : HasUnitDiameter (Set.range (vertex k)) := by
  rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
  unfold vertex
  apply chord (gap_cos_pos k)
  rcases le_total j.val i.val with h | h
  · exact ordered_angle k j.val i.val h i.isLt
  · rw [← Real.cos_neg (4 * (i.val : ℝ) * gap k - 4 * (j.val : ℝ) * gap k), neg_sub]
    exact ordered_angle k i.val j.val h j.isLt

noncomputable def regular (k : ℕ) : Set Plane := unitHull (Set.range (vertex k))

theorem regular_diameter (k : ℕ) : HasUnitDiameter (regular k) :=
  unitHull_diameter (vertices_diameter k)

theorem regular_vertex_mem (k : ℕ) (j : Fin (2 * k + 3)) : vertex k j ∈ regular k :=
  subset_unitHull (Set.range (vertex k)) ⟨j, rfl⟩

abbrev Grid := ℤ × ℤ

def closePair (p q : Grid) : Prop :=
  (p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2 ≤ ((2 : ℤ) ^ 55) ^ 2

def checked (points : List Grid) : Prop := ∀ p ∈ points, ∀ q ∈ points, closePair p q

noncomputable def point (p : Grid) : Plane :=
  ⟨(p.1 : ℝ) / 2 ^ 55, (p.2 : ℝ) / 2 ^ 55⟩

theorem grid_dist (p q : Grid) (h : closePair p q) : dist (point p) (point q) ≤ 1 := by
  unfold closePair at h
  have hc : ((p.1 : ℝ) - (q.1 : ℝ)) ^ 2 + ((p.2 : ℝ) - (q.2 : ℝ)) ^ 2 ≤
      ((2 : ℝ) ^ 55) ^ 2 := by exact_mod_cast h
  have hs : ‖point p - point q‖ ^ 2 ≤ 1 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    calc
      _ = (((p.1 : ℝ) - (q.1 : ℝ)) ^ 2 + ((p.2 : ℝ) - (q.2 : ℝ)) ^ 2) /
          ((2 : ℝ) ^ 55) ^ 2 := by
        simp only [Complex.sub_re, Complex.sub_im, point]
        ring
      _ ≤ 1 := (div_le_one (by norm_num : 0 < ((2 : ℝ) ^ 55) ^ 2)).mpr hc
  rw [dist_eq_norm]
  nlinarith [norm_nonneg (point p - point q)]

noncomputable def irregular (points : List Grid) : Set Plane :=
  unitHull (point '' {p | p ∈ points})

theorem irregular_diameter (points : List Grid) (h : checked points) :
    HasUnitDiameter (irregular points) := by
  apply unitHull_diameter
  rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩
  exact grid_dist p q (h p hp q hq)

theorem irregular_mem {points : List Grid} {p : Grid} (hp : p ∈ points) :
    point p ∈ irregular points :=
  subset_unitHull (point '' {x | x ∈ points}) ⟨p, hp, rfl⟩

/-- Slots 0 through 5 are the disk and orders 3, 5, 7, 9 and 11.
    Slots 6 through 23 take the irregular clouds in their original order. -/
noncomputable def family (clouds : Fin 18 → List Grid) (j : Fin 24) : Set Plane :=
  if j.val = 0 then disk
  else if j.val < 6 then regular (j.val - 1)
  else irregular (clouds ⟨j.val - 6, by omega⟩)

theorem family_diameter (clouds : Fin 18 → List Grid)
    (ok : ∀ i, checked (clouds i)) (j : Fin 24) :
    Metric.ediam (family clouds j) ≤ 1 := by
  apply (diameter_iff _).mp
  unfold family
  split
  · exact disk_diameter
  · split
    · exact regular_diameter _
    · exact irregular_diameter _ (ok _)

/-- Explicit finite tests replace the abstract diameter assumption.
    The integer checks on the actual point lists and GeometryAndTrees
    are still required. -/
theorem lower_of_checked_trials (clouds : Fin 18 → List Grid)
    (ok : ∀ i, checked (clouds i)) (geometry : GeometryAndTrees (family clouds)) :
    ENNReal.ofReal ((60445512758990871 : ℝ) / (2 : ℝ) ^ 56) ≤ originalConstant ∧
    ENNReal.ofReal (0.83885000000381 : ℝ) < originalConstant :=
  from_ediam (family clouds) (family_diameter clouds ok) geometry

end C13b.LowerTrials

#print axioms C13b.LowerTrials.disk_diameter
#print axioms C13b.LowerTrials.gap_pos
#print axioms C13b.LowerTrials.gap_scale
#print axioms C13b.LowerTrials.gap_cos_pos
#print axioms C13b.LowerTrials.ordered_angle
#print axioms C13b.LowerTrials.chord
#print axioms C13b.LowerTrials.vertices_diameter
#print axioms C13b.LowerTrials.regular_diameter
#print axioms C13b.LowerTrials.regular_vertex_mem
#print axioms C13b.LowerTrials.grid_dist
#print axioms C13b.LowerTrials.irregular_diameter
#print axioms C13b.LowerTrials.irregular_mem
#print axioms C13b.LowerTrials.family_diameter
#print axioms C13b.LowerTrials.lower_of_checked_trials
#print C13b.LowerTrials.family
#check C13b.LowerTrials.lower_of_checked_trials
