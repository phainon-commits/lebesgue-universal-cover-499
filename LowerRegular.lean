import LowerDisks

/-!
# Equality with the actual regular Reuleaux trial for every odd order

Write n = 2k + 3, δ = π/(2n). The two neighbors across a diameter
have indices i+k+1 and i+k+2 modulo n. They subtend π-2δ and π+2δ.
The two-contact lemma proves that the defining disk intersection itself
has diameter at most one.
-/

namespace C13b.LowerRegular

open C13b.LowerTrials C13b.LowerDisks

noncomputable def phase (k i : ℕ) : ℝ := 4 * (i : ℝ) * gap k

noncomputable def position (k i : ℕ) : Plane :=
  (2 * Real.cos (gap k))⁻¹ • unitVec (phase k i)

theorem one_wrap (k i : ℕ) (h : i < 2 * (2 * k + 3)) :
    position k i ∈ Set.range (vertex k) := by
  by_cases hi : i < 2 * k + 3
  · exact ⟨⟨i, hi⟩, rfl⟩
  · let j := i - (2 * k + 3)
    have hj : j < 2 * k + 3 := by dsimp [j]; omega
    have hn : i = j + (2 * k + 3) := by dsimp [j]; omega
    have hr : (i : ℝ) = (j : ℝ) + (2 * (k : ℝ) + 3) := by exact_mod_cast hn
    have ha : phase k i = phase k j + 2 * Real.pi := by
      unfold phase
      rw [hr]
      linarith only [gap_scale k]
    refine ⟨⟨j, hj⟩, ?_⟩
    change position k j = position k i
    simp only [position, ha, unitVec, Real.cos_add_two_pi, Real.sin_add_two_pi]

theorem radial (k i j : ℕ) : ‖position k i‖ = ‖position k j‖ := by
  simp only [position, norm_smul, norm_unitVec]

theorem exact_chord (k i j : ℕ)
    (h : Real.cos (phase k i - phase k j) = -Real.cos (2 * gap k)) :
    ‖position k i - position k j‖ = 1 := by
  have hr : 0 < 2 * Real.cos (gap k) := mul_pos (by norm_num) (gap_cos_pos k)
  have hd : dot2 (unitVec (phase k i)) (unitVec (phase k j)) =
      Real.cos (phase k i - phase k j) := by
    simp only [dot2_apply, unitVec_re, unitVec_im, Real.cos_sub]
  have hs : ‖unitVec (phase k i) - unitVec (phase k j)‖ ^ 2 = (2 * Real.cos (gap k)) ^ 2 := by
    rw [norm_sub_sq_dot2, norm_unitVec, norm_unitVec, hd, h, Real.cos_two_mul]
    ring
  have hn : ‖unitVec (phase k i) - unitVec (phase k j)‖ = 2 * Real.cos (gap k) := by
    nlinarith [norm_nonneg (unitVec (phase k i) - unitVec (phase k j))]
  unfold position
  rw [← smul_sub, norm_smul, Real.norm_of_nonneg (inv_pos.mpr hr).le, hn,
    inv_mul_cancel₀ hr.ne']

theorem adjacent_ne (k i j : ℕ) (h : phase k j - phase k i = 4 * gap k) :
    position k i ≠ position k j := by
  have hd := gap_pos k
  have hk : 0 ≤ (k : ℝ) * gap k := by positivity
  have hl : 0 < 4 * gap k := by linarith only [hd]
  have hu : 4 * gap k ≤ Real.pi := by linarith only [hd, hk, gap_scale k]
  have hc := Real.cos_lt_cos_of_nonneg_of_le_pi (le_refl (0 : ℝ)) hu hl
  have hr : 0 < 2 * Real.cos (gap k) := mul_pos (by norm_num) (gap_cos_pos k)
  intro same
  unfold position at same
  have he := congrArg (fun z : Plane => (2 * Real.cos (gap k)) • z) same
  simp only [smul_inv_smul₀ hr.ne'] at he
  have hid : Real.cos (phase k j - phase k i) =
      dot2 (unitVec (phase k j)) (unitVec (phase k i)) := by
    simp only [dot2_apply, unitVec_re, unitVec_im, Real.cos_sub]
  rw [← h, hid, he, dot2_self, norm_unitVec, Real.cos_zero] at hc
  norm_num at hc

theorem contacts (k : ℕ) (i : Fin (2 * k + 3)) :
    ∃ p ∈ Set.range (vertex k), ∃ q ∈ Set.range (vertex k),
      ‖p‖ = ‖vertex k i‖ ∧ ‖q‖ = ‖vertex k i‖ ∧
      ‖p - vertex k i‖ = 1 ∧ ‖q - vertex k i‖ = 1 ∧ p ≠ q := by
  have ha : phase k (i.val + k + 1) - phase k i.val = Real.pi - 2 * gap k := by
    simp only [phase, Nat.cast_add, Nat.cast_one]
    linarith only [gap_scale k]
  have hb : phase k (i.val + k + 2) - phase k i.val = 2 * gap k + Real.pi := by
    simp only [phase, Nat.cast_add, Nat.cast_ofNat]
    linarith only [gap_scale k]
  refine ⟨position k (i.val + k + 1), one_wrap _ _ (by omega),
    position k (i.val + k + 2), one_wrap _ _ (by omega),
    radial k (i.val + k + 1) i.val, radial k (i.val + k + 2) i.val, ?_, ?_, ?_⟩
  · exact exact_chord k (i.val + k + 1) i.val (by rw [ha, Real.cos_pi_sub])
  · exact exact_chord k (i.val + k + 2) i.val (by rw [hb, Real.cos_add_pi])
  · exact adjacent_ne k (i.val + k + 1) (i.val + k + 2) (by linarith only [ha, hb])

theorem intersection_diameter (k : ℕ) :
    HasUnitDiameter (disks (Set.range (vertex k))) :=
  disks_diameter (vertex k) (contacts k)

theorem regular_eq_disks (k : ℕ) :
    regular k = {x : Plane | ∀ i, dist x (vertex k i) ≤ 1} := by
  have hid : regular k = disks (Set.range (vertex k)) :=
    identify (vertices_diameter k) (intersection_diameter k)
  rw [hid]
  ext x
  constructor
  · exact fun h i => h (vertex k i) ⟨i, rfl⟩
  · rintro h _ ⟨i, rfl⟩
    exact h i

end C13b.LowerRegular

#print axioms C13b.LowerRegular.one_wrap
#print axioms C13b.LowerRegular.radial
#print axioms C13b.LowerRegular.exact_chord
#print axioms C13b.LowerRegular.adjacent_ne
#print axioms C13b.LowerRegular.contacts
#print axioms C13b.LowerRegular.intersection_diameter
#print axioms C13b.LowerRegular.regular_eq_disks
#check C13b.LowerRegular.regular_eq_disks
