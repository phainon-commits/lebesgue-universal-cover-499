/- Adapted from G. Du's C_13b upper-bound formalization (Apache-2.0).
   Modified for the three-orientation rational 499-gon. See NOTICE. -/
module

@[expose] public section

namespace C13b


def ONE_NAT : Nat := 1000000000000000000000000000000000000000000000000
def ONE : Int := 1000000000000000000000000000000000000000000000000
def ONE_SQ_NAT : Nat := 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

abbrev Iv := Int × Int
abbrev Vec2Iv := Iv × Iv

abbrev ZERO_IV : Iv := (0, 0)
abbrev ONE_IV : Iv := (1000000000000000000000000000000000000000000000000, 1000000000000000000000000000000000000000000000000)
abbrev HALF_IV : Iv := (500000000000000000000000000000000000000000000000, 500000000000000000000000000000000000000000000000)

@[inline] def divFloorNat (a : Int) (d : Nat) : Int :=
  match a with
  | .ofNat n => .ofNat (n / d)
  | .negSucc n => .negSucc (n / d)

@[inline] def divCeilNat (a : Int) (d : Nat) : Int :=
  -divFloorNat (-a) d

@[inline] def divFloor (a : Int) : Int := divFloorNat a ONE_NAT
@[inline] def divCeil (a : Int) : Int := -divFloorNat (-a) ONE_NAT

@[inline] def ivRat (num : Int) (den : Nat) : Iv :=
  let s := num * ONE
  (divFloorNat s den, divCeilNat s den)

@[inline] def ivAdd (a b : Iv) : Iv := (a.1 + b.1, a.2 + b.2)
@[inline] def ivSub (a b : Iv) : Iv := (a.1 - b.2, a.2 - b.1)
@[inline] def ivNeg (a : Iv) : Iv := (-a.2, -a.1)
@[inline] def ivUnion (a b : Iv) : Iv :=
  (if a.1 ≤ b.1 then a.1 else b.1, if a.2 ≥ b.2 then a.2 else b.2)

@[inline] def ivScaleInt (a : Iv) (k : Int) : Iv :=
  if k ≥ 0 then (a.1 * k, a.2 * k) else (a.2 * k, a.1 * k)

@[inline] def ivDivNat (a : Iv) (d : Nat) : Iv :=
  (divFloorNat a.1 d, divCeilNat a.2 d)

def ivMulPos (a c : Iv) : Iv :=
  let lo := if a.1 ≥ 0 then a.1 * c.1 else a.1 * c.2
  let hi := if a.2 ≥ 0 then a.2 * c.2 else a.2 * c.1
  (divFloor lo, divCeil hi)

def ivMul (a b : Iv) : Iv :=
  if a.1 ≥ 0 then
    if b.1 ≥ 0 then (divFloor (a.1 * b.1), divCeil (a.2 * b.2))
    else if b.2 ≤ 0 then (divFloor (a.2 * b.1), divCeil (a.1 * b.2))
    else (divFloor (a.2 * b.1), divCeil (a.2 * b.2))
  else if a.2 ≤ 0 then
    if b.1 ≥ 0 then (divFloor (a.1 * b.2), divCeil (a.2 * b.1))
    else if b.2 ≤ 0 then (divFloor (a.2 * b.2), divCeil (a.1 * b.1))
    else (divFloor (a.1 * b.2), divCeil (a.1 * b.1))
  else
    if b.1 ≥ 0 then (divFloor (a.1 * b.2), divCeil (a.2 * b.2))
    else if b.2 ≤ 0 then (divFloor (a.2 * b.1), divCeil (a.1 * b.1))
    else
      let p1 := a.1 * b.2
      let p2 := a.2 * b.1
      let p3 := a.1 * b.1
      let p4 := a.2 * b.2
      (divFloor (if p1 ≤ p2 then p1 else p2), divCeil (if p3 ≥ p4 then p3 else p4))

def ivSq (a : Iv) : Iv :=
  if a.1 ≥ 0 then (divFloor (a.1 * a.1), divCeil (a.2 * a.2))
  else if a.2 ≤ 0 then (divFloor (a.2 * a.2), divCeil (a.1 * a.1))
  else
    let m := if -a.1 ≥ a.2 then -a.1 else a.2
    (0, divCeil (m * m))

def ivInvPos (a : Iv) : Iv :=
  if a.1 > 0 then
    let al := a.1.natAbs
    let ah := a.2.natAbs
    (Int.ofNat (ONE_SQ_NAT / ah), Int.ofNat ((ONE_SQ_NAT + al - 1) / al))
  else (0, 0)

def ivInv (a : Iv) : Iv :=
  if a.1 > 0 then ivInvPos a
  else if a.2 < 0 then ivNeg (ivInvPos (ivNeg a))
  else (0, 0)

def ivDiv (a b : Iv) : Iv :=
  ivMul a (ivInv b)

def isqrtNewton (n : Nat) : Nat :=
  if n == 0 then 0
  else
    let rec go (fuel : Nat) (x : Nat) : Nat :=
      match fuel with
      | 0 => x
      | k + 1 =>
        if x == 0 then 0
        else
          let nx := (x + n / x) / 2
          if nx ≥ x then x else go k nx
    let x0 :=
      if n ≤ 1000000000000000000000000000000000000000000000000 then 1000000000000000000000000 else
      if n ≤ 1000000000000000000000000000000000000000000000000000000000000 then 1000000000000000000000000000000 else
      if n ≤ 1000000000000000000000000000000000000000000000000000000000000000000000000 then 1000000000000000000000000000000000000 else
      if n ≤ 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000 then 1000000000000000000000000000000000000000000 else
      if n ≤ 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 then 1000000000000000000000000000000000000000000000000 else
      if n ≤ 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 then 1000000000000000000000000000000000000000000000000000000 else
      if n ≤ 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 then 1000000000000000000000000000000000000000000000000000000000000 else
      if n ≤ 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 then 1000000000000000000000000000000000000000000000000000000000000000000 else
      if n ≤ 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 then 1000000000000000000000000000000000000000000000000000000000000000000000000 else n
    go 80 x0

def ivSqrt (a : Iv) : Iv :=
  if a.1 ≥ 0 then
    let nlo := a.1.natAbs * ONE_NAT
    let nhi := a.2.natAbs * ONE_NAT
    let r0 := isqrtNewton nlo
    let rlo := if r0 * r0 ≤ nlo then r0 else 0
    let r1 := isqrtNewton nhi
    let rhi :=
      if nhi ≤ r1 * r1 then r1
      else if nhi ≤ (r1 + 1) * (r1 + 1) then r1 + 1
      else nhi + 1
    (Int.ofNat rlo, Int.ofNat rhi)
  else (0, 0)

@[inline] def ivAbsHi (a : Iv) : Int :=
  let u := if a.1 < 0 then -a.1 else a.1
  let v := if a.2 < 0 then -a.2 else a.2
  if u ≥ v then u else v

@[inline] def ivMidPt (a : Iv) : Iv :=
  let m := divFloorNat (a.1 + a.2) 2
  (m, m)


def S3_IV : Iv := (1732050807568877293527446341505872366942805253810, 1732050807568877293527446341505872366942805253811)
def S3H_IV : Iv := (866025403784438646763723170752936183471402626905, 866025403784438646763723170752936183471402626906)

@[inline] def v2Add (a b : Vec2Iv) : Vec2Iv := (ivAdd a.1 b.1, ivAdd a.2 b.2)
@[inline] def v2Sub (a b : Vec2Iv) : Vec2Iv := (ivSub a.1 b.1, ivSub a.2 b.2)
@[inline] def v2Scale (c : Iv) (a : Vec2Iv) : Vec2Iv := (ivMul c a.1, ivMul c a.2)
@[inline] def v2Dot (a b : Vec2Iv) : Iv := ivAdd (ivMul a.1 b.1) (ivMul a.2 b.2)
@[inline] def v2Cross (a b : Vec2Iv) : Iv := ivSub (ivMul a.1 b.2) (ivMul a.2 b.1)
@[inline] def v2Dist2 (a b : Vec2Iv) : Iv := ivAdd (ivSq (ivSub a.1 b.1)) (ivSq (ivSub a.2 b.2))

def v2Refl60 (p : Vec2Iv) : Vec2Iv :=
  (ivAdd (ivNeg (ivDivNat p.1 2)) (ivMulPos p.2 S3H_IV),
   ivAdd (ivMulPos p.1 S3H_IV) (ivDivNat p.2 2))

def lineInterIv (n1 : Vec2Iv) (d1 : Iv) (n2 : Vec2Iv) (d2 : Iv) : Vec2Iv × Bool :=
  let det := v2Cross n1 n2
  if det.1 ≤ 0 && det.2 ≥ 0 then ((ZERO_IV, ZERO_IV), false)
  else
    let idet := ivInv det
    let px := ivMul (ivSub (ivMul d1 n2.2) (ivMul d2 n1.2)) idet
    let py := ivMul (ivSub (ivMul n1.1 d2) (ivMul n2.1 d1)) idet
    ((px, py), true)


end C13b
