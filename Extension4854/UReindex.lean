module

public import Extension4854.USegments

@[expose] public section
namespace C13b.UCheck

theorem Segment.transfer {s t : List ExactPlane} {p q : ExactPlane} {x y : V}
    {n : Nat} {a : Int} (e : s = t) (h : Segment t p q x y n a) :
    Segment s p q x y n a :=
  e.symm ▸ h

theorem Reads.transfer {s t : List ExactPlane} {p : ExactPlane} {i : Nat} {x : V}
    (e : s = t) (h : Reads p t i x) : Reads p s i x :=
  e.symm ▸ h

end C13b.UCheck
