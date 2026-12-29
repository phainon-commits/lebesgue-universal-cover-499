/- Adapted from G. Du's C_13b upper-bound formalization (Apache-2.0).
   Integer-only copies of the supporting-plane checks. See NOTICE. -/
module

public import LebesgueCover.CertCore

@[expose] public section

namespace C13b.UCheck

set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

@[inline] def v2Neg (a : Vec2Iv) : Vec2Iv := (ivNeg a.1, ivNeg a.2)

@[inline] def v2J (a : Vec2Iv) : Vec2Iv := (ivNeg a.2, a.1)

@[inline] def v2MulC (a b : Vec2Iv) : Vec2Iv :=
  (ivSub (ivMul a.1 b.1) (ivMul a.2 b.2), ivAdd (ivMul a.1 b.2) (ivMul a.2 b.1))

@[inline] def v2Exact (p : ExactPlane) : Vec2Iv := ((p.1, p.1), (p.2.1, p.2.1))

@[inline] def TWO_IV : Iv := (2 * ONE, 2 * ONE)

@[inline] def MTWO_IV : Iv := (-2 * ONE, -2 * ONE)

def aIv : Iv := ivRat (1253112450849061) 10000000000000000

def bVIv : Iv := ivRat (-612027335358113166155418892185) 10000000000000000000000000000000

def b0Iv : Iv := ivRat (368374080560408) 10000000000000000

def c0Iv : Iv := ivRat (1256921801227605) 10000000000000000

def εIv : Iv := ivRat (279759) 1000000000

def uIv : Vec2Iv := (ONE_IV, ZERO_IV)

def vIv : Vec2Iv := (HALF_IV, S3H_IV)

def wIv : Vec2Iv := (ivNeg HALF_IV, S3H_IV)

def jIv : Vec2Iv := v2J vIv

def kIv : Vec2Iv := v2Neg (v2J wIv)

def MIv (d : Iv) : Vec2Iv := (ivNeg HALF_IV, d)

def NIv (b : Iv) : Vec2Iv := v2Add (v2Scale (ivNeg HALF_IV) vIv) (v2Scale b jIv)

def LIv (c : Iv) : Vec2Iv := v2Add (v2Scale (ivNeg HALF_IV) wIv) (v2Scale c kIv)

def DIv (c : Iv) : Iv :=
  let l := LIv c
  ivAdd l.2 (ivSqrt (ivSub ONE_IV (ivSq (ivAdd l.1 HALF_IV))))

def meetIv (m l : Vec2Iv) : Vec2Iv :=
  let h := v2Sub l m
  let hh := v2Dot h h
  let s := ivSqrt (ivSub (ivDiv ONE_IV hh) (ivMul HALF_IV HALF_IV))
  v2Add (v2Scale HALF_IV (v2Add m l)) (v2Scale s (v2J h))

def haIv (m : Iv) : Vec2Iv :=
  let d := ivAdd ONE_IV (ivSq m)
  (ivDiv (ivSub ONE_IV (ivSq m)) d, ivDiv (ivMul TWO_IV m) d)

def DaIv : Iv := DIv aIv

def QIv : Vec2Iv := LIv aIv

def GIv : Vec2Iv := LIv DaIv

def MaIv : Vec2Iv := MIv aIv

def NaIv : Vec2Iv := NIv aIv

def NmaIv : Vec2Iv := NIv (ivNeg aIv)

def NbVIv : Vec2Iv := NIv bVIv

def NmbVIv : Vec2Iv := NIv (ivNeg bVIv)

def I0Iv : Vec2Iv := meetIv NaIv QIv

def VIv : Vec2Iv := meetIv NbVIv GIv

def pIv : Vec2Iv := haIv (ivMul MTWO_IV aIv)

def qIv : Vec2Iv := v2MulC vIv pIv

def fIv : Vec2Iv := (ivNeg S3H_IV, HALF_IV)

def e0Iv : Vec2Iv := (ivNeg S3H_IV, ivNeg HALF_IV)

def AminusIv : Vec2Iv := v2Refl60 qIv

def ZIv : Vec2Iv := (HALF_IV, ivNeg aIv)

def ZbIv : Vec2Iv := v2Add NmaIv vIv

def R0Iv : Vec2Iv := v2Scale (ivDiv HALF_IV (v2Dot (v2Neg pIv) fIv)) fIv

def s0Iv : Iv := ivSub (ivSqrt (ivSub ONE_IV (ivSq (ivSub HALF_IV R0Iv.1)))) R0Iv.2

def ZsIv : Vec2Iv := (HALF_IV, ivNeg s0Iv)

def prjIv : Iv := ivSub (ivSub HALF_IV εIv) (v2Dot e0Iv ZIv)

def UeIv : Vec2Iv := v2Add ZIv (v2Sub (v2Scale prjIv e0Iv) (v2Scale (ivSqrt (ivSub ONE_IV (ivSq prjIv))) (v2J e0Iv)))

def TeIv : Vec2Iv := meetIv ZsIv ZbIv

def nLLIv : Vec2Iv := v2Neg (v2J (v2Sub TeIv UeIv))

def dLLIv : Iv := v2Dot nLLIv UeIv

def nUZIv : Vec2Iv := v2Sub UeIv ZIv

def dUZIv : Iv := ivAdd ONE_IV (v2Dot nUZIv ZIv)

def nINIv : Vec2Iv := v2Sub I0Iv NaIv

def nVGIv : Vec2Iv := v2Sub VIv GIv

def d0Iv : Iv := DIv c0Iv

def Q0Iv : Vec2Iv := LIv c0Iv

def G0Iv : Vec2Iv := LIv d0Iv

def N0Iv : Vec2Iv := NIv b0Iv

def Nm0Iv : Vec2Iv := NIv (ivNeg b0Iv)

def RIv : Vec2Iv := meetIv N0Iv Q0Iv

def UIv : Vec2Iv := meetIv Nm0Iv G0Iv

def nRUIv : Vec2Iv := v2Neg (v2J (v2Sub UIv RIv))

def dRUIv : Iv := v2Dot nRUIv RIv

def pcIv : Vec2Iv := v2Sub UIv G0Iv

def vNormIv (v : Vec2Iv) : Iv := ivSqrt (ivAdd (ivSq v.1) (ivSq v.2))

abbrev GuardIv := Vec2Iv × Iv

def arcCutIv (c n : Vec2Iv) : GuardIv := (n, ivAdd (vNormIv n) (v2Dot n c))

def testArc (p : ExactPlane) (ctr dir : Vec2Iv) : Bool :=
  decide (0 ≤ (v2Dot (v2Exact p) dir).1) && checkExactArcPlane p ctr

def testCone (p : ExactPlane) (a b : GuardIv) : Bool :=
  let D := v2Cross a.1 b.1
  let s := v2Cross (v2Exact p) b.1
  let t := v2Cross a.1 (v2Exact p)
  decide (0 < D.1) && decide (0 ≤ s.1) && decide (0 ≤ t.1) &&
    decide ((ivAdd (ivMul s a.2) (ivMul t b.2)).2 ≤ (ivMul D (p.2.2, p.2.2)).1)

def outerPiece : Nat → ExactPlane → Bool
  | 0, p => testArc p ZIv (ZERO_IV, ivNeg ONE_IV)
  | 1, p => testCone p (nUZIv, dUZIv) (nLLIv, dLLIv)
  | 2, p => testArc p ZbIv (v2J qIv)
  | 3, p => testCone p (v2Neg qIv, HALF_IV) (v2Neg vIv, HALF_IV)
  | 4, p => testCone p (v2Neg vIv, HALF_IV) (v2Neg wIv, HALF_IV)
  | 5, p => testArc p MaIv (v2Neg (v2J pIv))
  | 6, p => testCone p (pIv, HALF_IV) (uIv, HALF_IV)
  | 7, p => testCone p (uIv, HALF_IV) (vIv, HALF_IV)
  | 8, p => testArc p NaIv jIv
  | 9, p => testArc p GIv kIv
  | 10, p => testCone p (wIv, HALF_IV) (v2Neg uIv, HALF_IV)
  | _, _ => false

abbrev Coef2 := Int × Int

abbrev Joint := Coef2 × Coef2 × Coef2 × Coef2 × Coef2 × Int

def ptIv (i : Coef2) : Vec2Iv := ((i.1,i.1),(i.2,i.2))

def box1 : Iv := (-ONE,ONE)

def box2 : Vec2Iv := (box1,box1)

def boxB : Iv := (-ONE,(ivNeg b0Iv).2)

def boxC : Iv := (-ONE,DaIv.2)

def jointIv (P n m s t v : Vec2Iv) (r : Iv) : Iv :=
  let a := ivSub (ivAdd (ivAdd (ivAdd (ivAdd (vNormIv n) (vNormIv m)) (vNormIv s))
    (vNormIv t)) (vNormIv v)) (ivMul r dRUIv)
  let h := ivAdd (ivAdd (v2Dot (v2Add n s) (NIv ZERO_IV))
    (v2Dot (v2Sub (v2Add m t) v) (LIv ZERO_IV))) (v2Dot v (MIv ZERO_IV))
  let k := ivAdd (ivAdd (ivMul (v2Dot (v2Sub n s) jIv) boxB)
    (ivMul (v2Dot (v2Sub m v) kIv) boxC)) (ivMul (ivAdd (v2Dot t kIv) v.2) box1)
  let e := ivAdd (v2Dot (v2Sub P (v2Add n m)) box2)
    (v2Dot (v2Sub (v2Scale r nRUIv) (v2Add s t)) box2)
  ivAdd (ivAdd a h) (ivAdd k e)

def testJoint (p : ExactPlane) (data : Joint) : Bool :=
  let (n,m,s,t,v,r) := data
  decide (0 ≤ r) &&
    decide ((jointIv (v2Exact p) (ptIv n) (ptIv m) (ptIv s) (ptIv t) (ptIv v)
      (r,r)).2 ≤ p.2.2)

def TNIv : Vec2Iv := v2Sub (meetIv NmbVIv QIv) NmbVIv

def testAtA (p : ExactPlane) : Bool :=
  testCone p (AminusIv, HALF_IV) (wIv, HALF_IV)

def testAtQ (p : ExactPlane) : Bool :=
  testArc p QIv kIv ||
  testCone p (arcCutIv NaIv nINIv) (arcCutIv QIv (v2Sub I0Iv QIv))

def testAtV (p : ExactPlane) : Bool :=
  testCone p (arcCutIv NbVIv (v2Sub VIv NbVIv)) (arcCutIv GIv nVGIv)

def testAtRU (p : ExactPlane) : Bool :=
  testCone p (arcCutIv NmbVIv TNIv) (nRUIv, dRUIv) ||
  testCone p (nRUIv, dRUIv) (arcCutIv G0Iv pcIv) ||
  testArc p G0Iv kIv

def testSingle (p : ExactPlane) : Bool :=
  testAtA p && testAtQ p && testAtV p && testAtRU p

def outerTest (k : Nat) (p : ExactPlane) : Bool :=
  if k = 11 then testCone p (uIv, HALF_IV) ((ZERO_IV,ONE_IV), ONE_IV)
  else outerPiece k p

/-- A finite family of halfplanes that can use the same placement. -/
def Ready (ps : List ExactPlane) : Prop :=
  ∀ p ∈ ps, (∃ k : Nat, outerTest k p = true) ∨
    (∃ j : Joint, testSingle p = true ∧ testJoint p j = true)

variable {ps : List ExactPlane}

theorem Ready.append {qs : List ExactPlane} (hp : Ready ps) (hq : Ready qs) :
    Ready (ps ++ qs) := by
  intro p h
  exact (List.mem_append.mp h).elim (hp p) (hq p)

theorem ready_outer (op : List (ExactPlane × Nat))
    (ho : op.all (fun a => outerTest a.2 a.1) = true) :
    Ready (op.map Prod.fst) := by
  intro p hp
  rcases List.mem_map.mp hp with ⟨⟨e,k⟩,he,rfl⟩
  exact Or.inl ⟨k,List.all_eq_true.mp ho (e,k) he⟩

theorem ready_top (up : List (ExactPlane × Joint))
    (hs : up.all (fun a => testSingle a.1) = true)
    (hj : up.all (fun a => testJoint a.1 a.2) = true) :
    Ready (up.map Prod.fst) := by
  intro p hp
  rcases List.mem_map.mp hp with ⟨⟨e,j⟩,he,rfl⟩
  exact Or.inr ⟨j,List.all_eq_true.mp hs (e,j) he,List.all_eq_true.mp hj (e,j) he⟩

end C13b.UCheck
