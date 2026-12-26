/-
Copyright (c) 2026 G. Du.
Licensed under the Apache License, Version 2.0.
Adapted from upper-bound-lean in the local upstream source at work/du.
This adaptation retains the polygon certificate and uses the 499-edge area target.
-/

module

public import LebesgueCover.IntervalCore


@[expose] public section

namespace C13b

abbrev ExactPlane := Int × Int × Int

@[inline] def exactVertNum (p1 p2 : ExactPlane) : Int × Int × Int :=
  let det := p1.1 * p2.2.1 - p1.2.1 * p2.1
  let nx := p1.2.2 * p2.2.1 - p2.2.2 * p1.2.1
  let ny := p1.1 * p2.2.2 - p2.1 * p1.2.2
  (nx, ny, det)


@[inline] def checkExactArcPlane (p : ExactPlane) (ctr : Vec2Iv) : Bool :=
  let nx := p.1; let ny := p.2.1; let d := p.2.2
  let normHi := (ivSqrt (0, divCeil (nx * nx + ny * ny))).2
  let dotHi := (v2Dot ((nx, nx), (ny, ny)) ctr).2
  decide (dotHi + normHi ≤ d)

@[inline] def checkExactHalfPlane (p : ExactPlane) (nIv : Vec2Iv) (dIv : Iv) : Bool :=
  let nx := p.1; let ny := p.2.1; let d := p.2.2
  let ex1 := nx - nIv.1.1; let ex2 := nIv.1.2 - nx
  let ex := if ex1 ≥ ex2 then ex1 else ex2
  let ey1 := ny - nIv.2.1; let ey2 := nIv.2.2 - ny
  let ey := if ey1 ≥ ey2 then ey1 else ey2
  let pad := (ex * 5 + ey * 6) / 10 + 2
  decide (ex ≥ 0 && ey ≥ 0 && dIv.2 + pad ≤ d)

def checkKPolyArea (i0 i1 i2 : Nat) (planes : List ExactPlane) : Bool :=
  match planes with
  | [] => false
  | p0 :: _ =>
    let lastP := planes.getLastD p0
    let rec buildVerts (prev : ExactPlane) (rest : List ExactPlane) (acc : List (Int × Int × Int)) :
        List (Int × Int × Int) × Bool :=
      match rest with
      | [] => (acc.reverse, true)
      | curr :: tl =>
        if curr.2.2 ≤ 0 then ([], false)
        else
          let v := exactVertNum prev curr
          if v.2.2 ≤ 0 then ([], false)
          else buildVerts curr tl (v :: acc)
    let vr := buildVerts lastP planes []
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
          let rec sumEdges (rest : List (Int × Int × Int)) (acc : Int) : Int × Bool :=
            match rest with
            | [] => (acc, true)
            | [vLast] =>
              let ncr := vLast.1 * v0.2.1 - vLast.2.1 * v0.1
              if ncr ≤ 0 then (0, false)
              else
                let den := (vLast.2.2 * v0.2.2).natAbs
                (acc + divCeilNat (ncr * ONE) den, true)
            | v1 :: v2 :: tl =>
              let ncr := v1.1 * v2.2.1 - v1.2.1 * v2.1
              if ncr ≤ 0 then (0, false)
              else
                let den := (v1.2.2 * v2.2.2).natAbs
                sumEdges (v2 :: tl) (acc + divCeilNat (ncr * ONE) den)
          let sr := sumEdges vr.1 0
          sr.2 && decide (sr.1 * 100000000 < 84408099 * 2 * ONE)


end C13b
