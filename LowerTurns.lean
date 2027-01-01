import LowerMirrors
import Mathlib.Algebra.Order.Floor.Ring

/-!
# Periods and the triangular / pentagonal angle window

The regular orbit has period 4δ = 2π/n, by an actual permutation of the
vertices. Angle reductions preserve membership for every point of the hull.
-/

namespace C13b.LowerTurns

open C13b.LowerTrials C13b.LowerRegular C13b.LowerEvidence C13b.LowerMirrors

def Turn (S : Set Plane) (a : ℝ) : Prop := ∀ z ∈ S, rotIso a z ∈ S

theorem rot_zero (z : Plane) : rotIso 0 z = z := by
  apply Complex.ext <;> simp [unitVec]

theorem rot_add (a b : ℝ) (z : Plane) :
    rotIso (a + b) z = rotIso a (rotIso b z) := by
  apply Complex.ext <;> simp [unitVec, Real.cos_add, Real.sin_add] <;> ring

theorem rev_rot (a : ℝ) (z : Plane) :
    reflIso 0 (rotIso a z) = rotIso (-a) (reflIso 0 z) := by
  apply Complex.ext <;> simp [unitVec] <;> ring

theorem rev_rev (z : Plane) : reflIso 0 (reflIso 0 z) = z :=
  (reflIso 0).apply_symm_apply z

theorem Turn.neg_of_mirror {S : Set Plane} {a : ℝ} (h : Turn S a)
    (hm : Mirror S 0) : Turn S (-a) := by
  intro z hz
  have hh := hm _ (h _ (hm z hz))
  rw [rev_rot, rev_rev] at hh
  exact hh

theorem Turn.natural {S : Set Plane} {a : ℝ} (h : Turn S a) (n : ℕ) :
    Turn S ((n : ℝ) * a) := by
  induction n with
  | zero =>
    intro z hz
    rw [Nat.cast_zero, zero_mul, rot_zero]
    exact hz
  | succ n ih =>
    intro z hz
    rw [Nat.cast_succ, add_mul, one_mul, rot_add]
    exact ih _ (h z hz)

theorem turns_int {S : Set Plane} {a : ℝ} (h : Turn S a) (h' : Turn S (-a))
    (n : ℤ) : Turn S ((n : ℝ) * a) := by
  obtain ⟨k, rfl | rfl⟩ := n.eq_nat_or_neg
  · rw [Int.cast_natCast]
    exact h.natural k
  · rw [Int.cast_neg, Int.cast_natCast, neg_mul, ← mul_neg]
    exact h'.natural k

theorem step_vertex (k i : ℕ) :
    rotIso (4 * gap k) (position k i) = position k (i + 1) := by
  have he : phase k (i + 1) = 4 * gap k + phase k i := by
    unfold phase
    push_cast
    ring
  apply Complex.ext <;>
    simp [position, unitVec, he, Real.cos_add, Real.sin_add] <;> ring

theorem step_regular (k : ℕ) : Turn (regular k) (4 * gap k) := by
  unfold Turn regular
  apply maps_hull
  rintro _ ⟨i, rfl⟩
  change rotIso (4 * gap k) (position k i.val) ∈ _
  rw [step_vertex]
  exact one_wrap k _ (by omega)

theorem regular_period (k : ℕ) (n : ℤ) :
    Turn (regular k) ((n : ℝ) * (4 * gap k)) :=
  turns_int (step_regular k) ((step_regular k).neg_of_mirror (regular_mirror k)) n

theorem full_period (S : Set Plane) (n : ℤ) :
    Turn S ((n : ℝ) * (2 * Real.pi)) := by
  apply turns_int
  · intro z hz
    have e : rotIso (2 * Real.pi) z = z := by
      apply Complex.ext <;> simp [unitVec]
    rwa [e]
  · intro z hz
    have e : rotIso (-(2 * Real.pi)) z = z := by
      apply Complex.ext <;> simp [unitVec]
    rwa [e]

/-- A complete period for every trial slot, before using the common
    symmetries of the triangular and pentagonal trials. -/
noncomputable def period (j : Fin 24) : ℝ :=
  if j.val = 0 then 2 * Real.pi
  else if j.val < 6 then 4 * gap (j.val - 1)
  else 2 * Real.pi

theorem period_pos (j : Fin 24) : 0 < period j := by
  unfold period
  split
  · positivity
  · split
    · exact mul_pos (by norm_num) (gap_pos _)
    · positivity

theorem test_period (j : Fin 24) (n : ℤ) :
    Turn (tests j) ((n : ℝ) * period j) := by
  unfold tests family period
  by_cases h : j.val = 0
  · simp only [if_pos h]
    exact full_period _ n
  simp only [if_neg h]
  by_cases h' : j.val < 6
  · simp only [if_pos h']
    exact regular_period _ n
  · simp only [if_neg h']
    exact full_period _ n

theorem fold_angle (a p : ℝ) (hp : 0 < p) :
    ∃ n : ℤ, 0 ≤ a + (n : ℝ) * p ∧ a + (n : ℝ) * p < p := by
  refine ⟨-⌊a / p⌋, ?_⟩
  have h₁ := (le_div_iff₀ hp).mp (Int.floor_le (a / p))
  have h₂ := (div_lt_iff₀ hp).mp (Int.lt_floor_add_one (a / p))
  rw [Int.cast_neg]
  constructor <;> linarith only [h₁, h₂]

theorem short_pose (j : Fin 24) (θ : ℝ) :
    ∃ α : ℝ, 0 ≤ α ∧ α < period j ∧
      ∀ z ∈ tests j, rotIso α z ∈ rotIso θ '' tests j := by
  obtain ⟨n, hl, hu⟩ := fold_angle θ (period j) (period_pos j)
  refine ⟨_, hl, hu, fun z hz => ⟨_, test_period j n _ hz, ?_⟩⟩
  exact (rot_add _ _ _).symm

/-- Folding the relative angle modulo 24 degrees by the exact relation
    2 · 72° − 120° = 24°. The signed representative has size at most 12°. -/
theorem joint_angles (a b : ℝ) :
    ∃ γ δ : ℝ, |δ| ≤ Real.pi / 15 ∧
      (∀ z ∈ regular 0, rotIso γ z ∈ rotIso a '' regular 0) ∧
      (∀ z ∈ regular 1, rotIso (γ + δ) z ∈ rotIso b '' regular 1) := by
  let p := 2 * Real.pi / 15
  obtain ⟨n, hl, hu⟩ := fold_angle (b - a + p / 2) p (by dsimp [p]; positivity)
  have he : p = 2 * (4 * gap 1) - 4 * gap 0 := by
    norm_num [p, gap] <;> ring
  let γ := a + ((-n : ℤ) : ℝ) * (4 * gap 0)
  let δ := b - a + (n : ℝ) * p
  have hc : γ + δ = b + ((2 * n : ℤ) : ℝ) * (4 * gap 1) := by
    unfold γ δ
    rw [he]
    push_cast
    ring
  refine ⟨γ, δ, ?_, ?_, ?_⟩
  · have hp : p = 2 * Real.pi / 15 := rfl
    unfold δ
    rw [abs_le]
    constructor <;> linarith only [hl, hu, hp]
  · intro z hz
    exact ⟨_, regular_period 0 (-n) z hz, (rot_add _ _ _).symm⟩
  · rw [hc]
    intro z hz
    exact ⟨_, regular_period 1 (2 * n) z hz, (rot_add _ _ _).symm⟩

end C13b.LowerTurns

#print axioms C13b.LowerTurns.rot_zero
#print axioms C13b.LowerTurns.rot_add
#print axioms C13b.LowerTurns.rev_rot
#print axioms C13b.LowerTurns.rev_rev
#print axioms C13b.LowerTurns.Turn.neg_of_mirror
#print axioms C13b.LowerTurns.Turn.natural
#print axioms C13b.LowerTurns.turns_int
#print axioms C13b.LowerTurns.step_vertex
#print axioms C13b.LowerTurns.step_regular
#print axioms C13b.LowerTurns.regular_period
#print axioms C13b.LowerTurns.full_period
#print axioms C13b.LowerTurns.period_pos
#print axioms C13b.LowerTurns.test_period
#print axioms C13b.LowerTurns.fold_angle
#print axioms C13b.LowerTurns.short_pose
#print axioms C13b.LowerTurns.joint_angles
#check C13b.LowerTurns.joint_angles
