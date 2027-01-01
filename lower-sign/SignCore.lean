import Init

/-!
# Certificates for sparse signed quadratic polynomials

Variables are labelled by singleton masks. A false bit denotes +1. Label 0
is the constant +1. Each original coefficient has a mask with at most two
set bits. Splitting at a label creates two smaller problems by substitution.
A leaf provides two integer prices per monomial. The verifier derives its
best constant for those prices by taking the minimum over four signs.
Prices are arbitrary. Their generation procedure has no role in the proof.
-/

namespace SignCube
set_option autoImplicit false

abbrev Assignment := Nat → Bool
abbrev Terms := List (Nat × Int)
abbrev Prices := List (Int × Int)

structure Atom where
  i : Nat
  j : Nat
  c : Int

abbrev Poly := List Atom

/-- Strip the lowest set bit and take the difference to recover it. -/
def decode (mc : Nat × Int) : Atom :=
  let hi := mc.1 &&& (mc.1 - 1)
  ⟨mc.1 - hi, hi, mc.2⟩

def sign (x : Bool) (v : Int) := if x then -v else v

def val (x : Assignment) (a : Atom) := sign (x a.i) (sign (x a.j) a.c)

def eval (x : Assignment) : Poly → Int
  | [] => 0
  | a :: p => val x a + eval x p

def flags (m : Nat) : Assignment := fun i => decide ((m &&& i) ≠ 0)

def fixed (x : Assignment) : Assignment := fun i => if i = 0 then false else x i

def polynomial (rows : Terms) (x : Assignment) : Int := eval (fixed x) (rows.map decode)

def Lower (p : Poly) (m : Int) : Prop := ∀ x : Assignment, x 0 = false → m ≤ eval x p

/-- Substitution of a single sign, without reordering or dropping any terms. -/
def freeze (k : Nat) (b : Bool) (a : Atom) : Atom :=
  ⟨if a.i = k then 0 else a.i, if a.j = k then 0 else a.j,
    sign (if a.i = k then b else false) (sign (if a.j = k then b else false) a.c)⟩

theorem sign_false (z : Int) : sign false z = z := rfl

theorem sign_swap (u v : Bool) (z : Int) : sign u (sign v z) = sign v (sign u z) := by
  cases u <;> cases v <;> rfl

theorem freeze_val {x : Assignment} {k : Nat} {b : Bool} (h : x k = b) (h0 : x 0 = false)
    (a : Atom) : val x (freeze k b a) = val x a := by
  by_cases hi : a.i = k
  · by_cases hj : a.j = k
    · simp only [val,freeze,hi,hj,↓reduceIte,h0,h,sign_false]
    · simp only [val,freeze,hi,if_neg hj,↓reduceIte,h0,h,sign_false]
      exact sign_swap _ _ _
  · by_cases hj : a.j = k
    · simp only [val,freeze,if_neg hi,hj,↓reduceIte,h0,h,sign_false]
    · simp only [val,freeze,if_neg hi,if_neg hj,sign_false]

theorem freeze_eval {x : Assignment} {k : Nat} {b : Bool} (h : x k = b) (h0 : x 0 = false)
    (p : Poly) : eval x (p.map (freeze k b)) = eval x p := by
  induction p with
  | nil => rfl
  | cons a p ih => simp only [List.map_cons, eval, freeze_val h h0, ih]

theorem fork {p : Poly} {m : Int} (k : Nat)
    (hp : Lower (p.map (freeze k false)) m)
    (hn : Lower (p.map (freeze k true)) m) : Lower p m := by
  intro x h0
  cases h : x k with
  | false => rw [← freeze_eval h h0 p]; exact hp x h0
  | true => rw [← freeze_eval h h0 p]; exact hn x h0

/-! ## Four-entry local comparison -/

def residual (a : Atom) (p : Int × Int) (s t : Bool) :=
  let x := if a.i = 0 then false else s
  let y := if a.j = 0 then false else t
  sign x (sign y a.c) - sign x p.1 - sign y p.2

def localMin (a : Atom) (p : Int × Int) :=
  min (min (residual a p false false) (residual a p false true))
      (min (residual a p true false) (residual a p true true))

theorem localMin_le (a : Atom) (p : Int × Int) (s t : Bool) :
    localMin a p ≤ residual a p s t := by
  unfold localMin
  cases s <;> cases t
  · exact Int.le_trans (Int.min_le_left _ _) (Int.min_le_left _ _)
  · exact Int.le_trans (Int.min_le_left _ _) (Int.min_le_right _ _)
  · exact Int.le_trans (Int.min_le_right _ _) (Int.min_le_left _ _)
  · exact Int.le_trans (Int.min_le_right _ _) (Int.min_le_right _ _)

theorem local_bound {x : Assignment} (h : x 0 = false) (a : Atom) (p : Int × Int) :
    localMin a p + sign (x a.i) p.1 + sign (x a.j) p.2 ≤ val x a := by
  have hx (k : Nat) : (if k = 0 then false else x k) = x k := by
    by_cases hk : k = 0 <;> simp [hk,h]
  have hl := localMin_le a p (x a.i) (x a.j)
  simp only [residual, hx] at hl
  unfold val
  omega

/-! ## Addition and minimization of a sparse affine expression -/

def combined (k : Nat) (v : Int) : Terms → Terms
  | [] => [(k,v)]
  | (j,a) :: ls =>
    if k = j then (j, v+a) :: ls else (j,a) :: combined k v ls

def linear (x : Assignment) : Terms → Int
  | [] => 0
  | (i,v) :: ls => sign (x i) v + linear x ls

theorem sign_add (b : Bool) (u v : Int) : sign b (u + v) = sign b u + sign b v := by
  cases b
  · rfl
  · exact Int.neg_add _ _

theorem combined_linear (x : Assignment) (k : Nat) (v : Int) (l : Terms) :
    linear x (combined k v l) = sign (x k) v + linear x l := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    obtain ⟨j,a⟩ := p
    by_cases he : k = j
    · subst k
      simp only [combined, if_pos rfl, linear, sign_add, Int.add_assoc]
    · simp only [combined, if_neg he, linear, ih]
      omega

def linearMin : Terms → Int
  | [] => 0
  | (_,v) :: ls => min v (-v) + linearMin ls

theorem linearMin_le (x : Assignment) (l : Terms) : linearMin l ≤ linear x l := by
  induction l with
  | nil => exact Int.le_refl _
  | cons p l ih =>
    obtain ⟨j,v⟩ := p
    rw [linearMin, linear]
    apply Int.add_le_add _ ih
    cases x j
    · exact Int.min_le_left _ _
    · exact Int.min_le_right _ _

structure Affine where
  offset : Int
  fields : Terms

def accumulate (a : Atom) (p : Int × Int) (l : Affine) : Affine :=
  ⟨localMin a p + l.offset, combined a.i p.1 (combined a.j p.2 l.fields)⟩

def report : Poly → Prices → Affine
  | [], _ => ⟨0, []⟩
  | a :: q, ps => accumulate a (ps.headD (0,0)) (report q ps.tail)

theorem affine_le {x : Assignment} (h : x 0 = false) (q : Poly) (ps : Prices) :
    (report q ps).offset + linear x (report q ps).fields ≤ eval x q := by
  induction q generalizing ps with
  | nil => exact Int.le_refl _
  | cons a q ih =>
    have h1 := local_bound h a (ps.headD (0,0))
    have h2 := ih ps.tail
    simp only [report, accumulate, combined_linear, eval]
    omega

def verify (q : Poly) (ps : Prices) (m : Int) : Bool :=
  let l := report q ps
  decide (q.length = ps.length ∧ m ≤ l.offset + linearMin l.fields)

theorem leaf (q : Poly) (ps : Prices) (m : Int) (h : verify q ps m = true) : Lower q m := by
  intro x hx
  unfold verify at h
  have hl := (of_decide_eq_true h).2
  exact Int.le_trans hl (Int.le_trans
    (Int.add_le_add_left (linearMin_le x (report q ps).fields) _)
    (affine_le hx q ps))

/-! ## The exact minimum and the original normalization -/

def Q : Int := 2 ^ 55

def F2 : Int := (200 * Q * 2 ^ 256) ^ 2

def divisor (weight : Int) := weight * F2

def Minimum (rows : Terms) (arg : Nat) (m : Int) : Prop :=
  polynomial rows (flags arg) = m ∧ ∀ x, m ≤ polynomial rows x

theorem attained {rows : Terms} {arg : Nat} {m : Int}
    (h : Lower (rows.map decode) m) (ha : polynomial rows (flags arg) = m) :
    Minimum rows arg m :=
  ⟨ha, fun x => h (fixed x) rfl⟩

/-- The quotient comes from the polynomial at every assignment. -/
def numerator (rows : Terms) (w : Int) (x : Assignment) :=
  polynomial rows x * Q / divisor w

theorem numerator_min {rows : Terms} {arg : Nat} {m w n : Int}
    (h : Minimum rows arg m) (hd : 0 < divisor w)
    (he : m * Q / divisor w = n) :
    numerator rows w (flags arg) = n ∧ ∀ x, n ≤ numerator rows w x := by
  constructor
  · unfold numerator
    rw [h.1,he]
  · intro x
    unfold numerator
    rw [← he]
    exact Int.ediv_le_ediv hd (Int.mul_le_mul_of_nonneg_right (h.2 x) (by decide))

/-- A certificate at the requested integral threshold. -/
theorem requested {rows : Terms} {arg : Nat} {m w n : Int}
    (h : Minimum rows arg m) (hd : 0 < divisor w) (he : m * Q / divisor w = n)
    {required : Int} (hh : required ≤ n) (x : Assignment) :
    required ≤ numerator rows w x :=
  Int.le_trans hh ((numerator_min h hd he).2 x)

end SignCube

#check SignCube.fork
#check SignCube.leaf
#check SignCube.attained
#check SignCube.numerator_min
#print axioms SignCube.fork
#print axioms SignCube.leaf
#print axioms SignCube.attained
#print axioms SignCube.numerator_min
