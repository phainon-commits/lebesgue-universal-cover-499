import Init.Data.Rat.Lemmas

/-! Integer half-planes and the exact cyclic fan sum, without geometric hypotheses. -/
namespace UpperArea

structure Line where
  a : Int
  b : Int
  c : Int
deriving DecidableEq

structure Window where
  left : Line
  right : Line
deriving DecidableEq

structure Vertex where
  x : Int
  y : Int
  z : Int

/-- Intersection in homogeneous coordinates, with the signed determinant as denominator. -/
def meet (i j : Line) : Vertex :=
  ⟨i.c*j.b - j.c*i.b, i.a*j.c - j.a*i.c, i.a*j.b - j.a*i.b⟩

def shift (s : Window) (r : Line) : Window := ⟨s.right, r⟩

def finish (s : Window) : List Line → Window
  | [] => s
  | r :: rs => finish (shift s r) rs

def start (rs : List Line) : Window :=
  finish ⟨⟨0,0,0⟩,⟨0,0,0⟩⟩ rs

def wedge (u v : Vertex) : Int := u.x * v.y - u.y * v.x

def divisor (u v : Vertex) : Int := 2 * u.z * v.z

/-- Half the signed determinant of successive Cartesian intersection points. -/
def fanTerm (u v : Vertex) : Rat :=
  (wedge u v : Rat) / (divisor u v : Rat)

def fanSum (s : Window) : List Line → Rat
  | [] => 0
  | r :: rs => fanTerm (meet s.left s.right) (meet s.right r) + fanSum (shift s r) rs

/-- The file's cyclic order. The first term uses the last two rows and the first row.
The positivity of every denominator will be checked separately. -/
def shoelace (rs : List Line) : Rat :=
  fanSum (start rs) rs

end UpperArea
