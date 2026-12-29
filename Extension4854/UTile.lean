module

public import Extension4854.UReindex

/-! Keep the type of each summary opaque to definitional reduction during joins. -/

@[expose] public section
namespace C13b.UCheck

structure Tile (s : List ExactPlane) (p q : ExactPlane) (x y : V) (n : Nat) (a : Int) : Prop where
  full : Segment s p q x y n a

structure Mark (p : ExactPlane) (s : List ExactPlane) (i : Nat) (v : V) : Prop where
  full : Reads p s i v

variable {p q r : ExactPlane} {s t : List ExactPlane} {x y z v : V}
    {n m i : Nat} {a b : Int}

theorem Tile.join (h : Tile s p q x y n a) (k : Tile t q r y z m b) :
    Tile (s ++ t) p r x z (n + m) (a + b) :=
  ⟨Segment.join h.full k.full⟩

theorem Tile.left (h : Tile s p q x y n a) (k : Tile t q r y z m b) (u : Mark p s i v) :
    Mark p (s ++ t) i v :=
  ⟨Segment.left h.full k.full u.full⟩

theorem Tile.right (h : Tile s p q x y n a) (k : Tile t q r y z m b) (u : Mark q t i v) :
    Mark p (s ++ t) (n + i) v :=
  ⟨Segment.right h.full k.full u.full⟩

theorem Tile.transfer (e : s = t) (h : Tile t p q x y n a) :
    Tile s p q x y n a :=
  e.symm ▸ h

theorem Mark.transfer (e : s = t) (h : Mark p t i v) : Mark p s i v :=
  e.symm ▸ h

end C13b.UCheck
