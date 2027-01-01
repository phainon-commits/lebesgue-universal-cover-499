import LowerTrials

/-!
# The triangular checker for the eighteen mirror-symmetric test sets

One half of each table has x ≥ 0. Store (x,y+Q) with Q = 2^55.
For arbitrary signs of the two x coordinates, the worst horizontal gap
is their sum. Expanding the vertical square gives a test in naturals.
-/

namespace C13b.LowerGrid

open C13b.LowerTrials

abbrev Sample := ℕ × ℕ

def original (p : Sample) : Grid := ((p.1 : ℤ), (p.2 : ℤ) - 2 ^ 55)

def reflected (p : Sample) : Grid := (-(p.1 : ℤ), (p.2 : ℤ) - 2 ^ 55)

def expand (xs : List Sample) : List Grid :=
  xs.map original ++ xs.tail.reverse.tail.map reflected

def pair (p q : Sample) : Bool :=
  Nat.ble ((p.1 + q.1) * (p.1 + q.1) + p.2 * p.2 + q.2 * q.2)
    (((2 : ℕ) ^ 55) ^ 2 + 2 * p.2 * q.2)

def row (p : Sample) : List Sample → Bool
  | [] => true
  | q :: qs => pair p q && row p qs

def audit : List Sample → Bool
  | [] => true
  | p :: ps => row p (p :: ps) && audit ps

theorem pair_symm {p q : Sample} (h : pair p q = true) : pair q p = true := by
  unfold pair at h ⊢
  rw [Nat.add_comm q.1 p.1, Nat.add_right_comm _ (q.2 * q.2) (p.2 * p.2),
    Nat.mul_right_comm 2 q.2 p.2]
  exact h

theorem row_sound (p : Sample) (xs : List Sample) (h : row p xs = true) :
    ∀ q ∈ xs, pair p q = true := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [row, Bool.and_eq_true_iff] at h
    intro q hq
    rcases List.mem_cons.mp hq with rfl | htail
    · exact h.1
    · exact ih h.2 q htail

theorem audit_sound (xs : List Sample) (h : audit xs = true) :
    ∀ p ∈ xs, ∀ q ∈ xs, pair p q = true := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [audit, Bool.and_eq_true_iff] at h
    have first := row_sound x (x :: xs) h.1
    intro p hp q hq
    rcases List.mem_cons.mp hp with rfl | hpt
    · exact first q hq
    rcases List.mem_cons.mp hq with rfl | hqt
    · exact pair_symm (first p hp)
    · exact ih h.2 p hpt q hqt

theorem pair_sound {p q : Sample} (h : pair p q = true) {u v : Grid}
    (hu : u = original p ∨ u = reflected p)
    (hv : v = original q ∨ v = reflected q) : closePair u v := by
  rw [pair, Nat.ble_eq] at h
  have hi : ((p.1 : ℤ) + q.1) * ((p.1 : ℤ) + q.1) + (p.2 : ℤ) * p.2 +
      (q.2 : ℤ) * q.2 ≤ ((2 : ℤ) ^ 55) ^ 2 + 2 * (p.2 : ℤ) * q.2 := by
    exact_mod_cast h
  have hx : (0 : ℤ) ≤ (p.1 : ℤ) * (q.1 : ℤ) := by positivity
  rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;>
    simp only [closePair, original, reflected] <;> linarith only [hi, hx]

theorem recover {xs : List Sample} {u : Grid} (h : u ∈ expand xs) :
    ∃ p ∈ xs, u = original p ∨ u = reflected p := by
  rcases List.mem_append.mp h with h₀ | h₁
  · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp h₀
    exact ⟨p, hp, Or.inl rfl⟩
  · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp h₁
    exact ⟨p, List.mem_of_mem_tail (List.mem_reverse.mp (List.mem_of_mem_tail hp)), Or.inr rfl⟩

theorem checked_of_audit {xs : List Sample} (h : audit xs = true) : checked (expand xs) := by
  intro u hu v hv
  obtain ⟨p, hp, hpu⟩ := recover hu
  obtain ⟨q, hq, hqv⟩ := recover hv
  exact pair_sound (audit_sound xs h p hp q hq) hpu hqv

end C13b.LowerGrid

#print axioms C13b.LowerGrid.pair_symm
#print axioms C13b.LowerGrid.row_sound
#print axioms C13b.LowerGrid.audit_sound
#print axioms C13b.LowerGrid.pair_sound
#print axioms C13b.LowerGrid.recover
#print axioms C13b.LowerGrid.checked_of_audit
