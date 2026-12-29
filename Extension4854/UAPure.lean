/-
Copyright (c) 2026 G. Du.
Licensed under the Apache License, Version 2.0.

The area soundness proof is adapted from LebesgueCover.PolygonSound.
The target is the supplied fraction N / D. The vertex and edge recursions
are imported from the original certificate.
-/

module

public import LebesgueCover.CertCore

@[expose] public section
namespace C13b

/-- The original fan-area calculation with an arbitrary fraction in the final comparison. -/
def checkUPolyAreaCore (i0 i1 i2 N D : Nat) (planes : List ExactPlane) : Bool :=
  match planes with
  | [] => false
  | p0 :: _ =>
    let lastP := planes.getLastD p0
    let vr := checkKPolyArea.buildVerts lastP planes []
    if !vr.2 then false
    else
      let okSpan :=
        match vr.1[i0]?, vr.1[i1]?, vr.1[i2]? with
        | some a, some b, some c =>
          decide (a.1 * b.2.1 - a.2.1 * b.1 > 0 &&
                  b.1 * c.2.1 - b.2.1 * c.1 > 0 &&
                  c.1 * a.2.1 - c.2.1 * a.1 > 0)
        | _, _, _ => false
      if !okSpan then false
      else
        match vr.1 with
        | [] => false
        | v0 :: _ =>
          let sr := checkKPolyArea.sumEdges v0 vr.1 0
          sr.2 && decide (sr.1 * (D : Int) < (N : Int) * 2 * ONE)

/-- Check whether the rounded fan-area bound is strictly below N / D, with D positive. -/
def checkUPolyArea (i0 i1 i2 N D : Nat) (planes : List ExactPlane) : Bool :=
  decide (0 < D) && checkUPolyAreaCore i0 i1 i2 N D planes

end C13b
