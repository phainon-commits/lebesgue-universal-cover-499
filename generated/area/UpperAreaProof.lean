import UpperAreaCore

/-! Check cyclic triples in contiguous blocks. No reduction of a long rational sum is needed. -/
namespace UpperArea

def grid : Nat := 1000000000000000000000000000000000000

def units (k : Nat) : Rat := (k : Rat) / (grid : Rat)

def tick (u v : Vertex) : Nat :=
  (wedge u v).toNat * grid / (divisor u v).toNat + 1

def edgeCheck (u v : Vertex) (c : Int) : Bool :=
  decide (0 < c ∧ 0 < u.z ∧ 0 < v.z ∧ 0 < wedge u v ∧
    0 < divisor u v ∧ wedge u v * (grid : Int) < (tick u v : Int) * divisor u v)

structure Report where
  last : Window
  count : Nat
  upward : Nat
  cost : Nat
  accepted : Bool
deriving DecidableEq

def cell (s : Window) (x : Line) : Report :=
  let u := meet s.left s.right
  let v := meet s.right x
  ⟨shift s x, 1, if s.right.b ≤ 0 ∧ 0 < x.b then 1 else 0, tick u v, edgeCheck u v s.right.c⟩

def link (p q : Report) : Report :=
  ⟨q.last, p.count + q.count, p.upward + q.upward, p.cost + q.cost, p.accepted && q.accepted⟩

def scan (s : Window) : List Line → Report
  | [] => ⟨s, 0, 0, 0, true⟩
  | r :: rs => link (cell s r) (scan (shift s r) rs)

/-- Arithmetic orientation, positive denominators and a single upward crossing of the
normal sequence. This condition is distinct from a statement about Lebesgue measure. -/
def Ordered (rows : List Line) : Prop :=
  (scan (start rows) rows).accepted = true ∧ (scan (start rows) rows).upward = 1

theorem link_assoc (x y z : Report) : link (link x y) z = link x (link y z) := by
  simp only [link, Nat.add_assoc, Bool.and_assoc]

theorem scan_append (s : Window) (xs ys : List Line) :
    scan s (xs ++ ys) = link (scan s xs) (scan (scan s xs).last ys) := by
  induction xs generalizing s with
  | nil =>
    change scan s ys = link ⟨s,0,0,0,true⟩ (scan s ys)
    cases scan s ys
    simp only [link, Nat.zero_add, Bool.true_and]
  | cons r rs ih =>
    change link (cell s r) (scan (shift s r) (rs ++ ys)) =
      link (link (cell s r) (scan (shift s r) rs)) (scan (scan (shift s r) rs).last ys)
    rw [ih]
    exact (link_assoc _ _ _).symm

theorem glue {s : Window} {x y : List Line} {p q : Report}
    (h : scan s x = p) (k : scan p.last y = q) :
    scan s (x ++ y) = link p q := by
  rw [scan_append, h, k]

theorem scan_count (s : Window) (rs : List Line) : (scan s rs).count = rs.length := by
  induction rs generalizing s with
  | nil => rfl
  | cons r rs ih =>
    change 1 + (scan (shift s r) rs).count = rs.length + 1
    rw [ih, Nat.add_comm]

theorem scan_finish (s : Window) (rs : List Line) : (scan s rs).last = finish s rs := by
  induction rs generalizing s with
  | nil => rfl
  | cons r rs ih => exact ih (shift s r)

theorem start_eq_finish (s : Window) (rs : List Line) (h : 2 ≤ rs.length) :
    start rs = finish s rs := by
  cases rs with
  | nil => exact False.elim ((by decide : ¬ 2 ≤ 0) h)
  | cons r rs =>
    cases rs with
    | nil => exact False.elim ((by decide : ¬ 2 ≤ 1) h)
    | cons q qs => rfl

theorem fraction_lt (n d : Int) (k : Nat) (hd : 0 < d)
    (hk : n * (grid : Int) < (k : Int) * d) : (n : Rat) / d < units k := by
  have hs : (0 : Rat) < (grid : Rat) := Rat.natCast_pos.mpr (by decide)
  have h : (n : Rat) * (grid : Rat) < (k : Rat) * (d : Rat) := by
    simpa only [Rat.intCast_mul, Rat.intCast_natCast] using Rat.intCast_lt_intCast.mpr hk
  apply (Rat.div_lt_iff (Rat.intCast_pos.mpr hd)).mpr
  unfold units
  rw [Rat.div_def, Rat.mul_assoc, Rat.mul_comm (grid : Rat)⁻¹, ← Rat.mul_assoc]
  exact (Rat.lt_div_iff hs).mpr h

theorem term_le (u v : Vertex) (c : Int) (h : edgeCheck u v c = true) :
    fanTerm u v ≤ units (tick u v) := by
  unfold edgeCheck at h
  obtain ⟨_, _, _, _, hd, hk⟩ := of_decide_eq_true h
  exact Rat.le_of_lt (fraction_lt _ _ _ hd hk)

theorem units_add (a b : Nat) : units (a+b) = units a + units b := by
  simp only [units, Rat.natCast_add, Rat.div_def, Rat.add_mul]

theorem fanSum_le (s : Window) (rs : List Line) (h : (scan s rs).accepted = true) :
    fanSum s rs ≤ units (scan s rs).cost := by
  induction rs generalizing s with
  | nil =>
    change (0 : Rat) ≤ (0 : Rat) / grid
    rw [Rat.div_def, Rat.zero_mul]
    exact Rat.le_refl
  | cons r rs ih =>
    change ((cell s r).accepted && (scan (shift s r) rs).accepted) = true at h
    have hs := Bool.and_eq_true_iff.mp h
    have ht := term_le (meet s.left s.right) (meet s.right r) s.right.c hs.1
    have hr := ih (shift s r) hs.2
    rw [fanSum]
    change _ ≤ units ((cell s r).cost + (scan (shift s r) rs).cost)
    rw [units_add]
    exact Rat.le_trans (Rat.add_le_add_right.mpr ht) (Rat.add_le_add_left.mpr hr)

/-- Closing the final window accounts for the two edges crossing the file seam. -/
theorem certify {s : Window} {rs : List Line} {n k : Nat} {goal : Rat}
    (h : scan s rs = ⟨s, n, 1, k, true⟩) (hn : 2 ≤ n) (hg : units k < goal) :
    rs.length = n ∧ Ordered rs ∧ shoelace rs < goal := by
  have hc : rs.length = n := by rw [← scan_count s, h]
  have hs : start rs = s := by
    rw [start_eq_finish s rs (hc.symm ▸ hn), ← scan_finish, h]
  have hb := fanSum_le s rs (by rw [h])
  rw [h] at hb
  refine ⟨hc, ?_, ?_⟩
  · unfold Ordered
    rw [hs, h]
    exact ⟨rfl, rfl⟩
  · unfold shoelace
    rw [hs]
    exact Rat.not_le.mp (fun hle => Rat.not_le.mpr hg (Rat.le_trans hle hb))

end UpperArea
