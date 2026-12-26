"""Replay a fully explicit five-vector certificate for every upper half-plane."""
import sys
import argparse
from pathlib import Path
sys.path.insert(0,str(Path(__file__).parent))
from gamma499 import *
def q(x):return int((x*10**48).to_integral_value())
def fmt(data):
    return '('+', '.join('('+str(q(x))+', '+str(q(y))+')' for x,y in data[:5])+', '+str(q(data[5]))+')'
trials=[build(i) for i in range(346,405)]
if min(t for _,t in trials) <= D('3.96e-13'):
    raise ValueError('Pre-rounding estimate outside the expected range')
out=(Path(__file__).resolve().parents[1]/'LebesgueCover/EdgeData.lean')
source="""module

public import LebesgueCover.JointTop
public import LebesgueCover.SingleTop
public import LebesgueCover.Poly499

@[expose] public section

namespace C13b.ZG

set_option maxRecDepth 12000
set_option maxHeartbeats 4000000

/-- Joint disk certificates for zero-based edges 346 through 404. -/
def jointList : List Joint := [
  """+',\n  '.join(fmt(x) for x,_ in trials)+"""
]

def outerTags : List Nat :=
  List.replicate 14 0 ++ [1] ++ List.replicate 29 2 ++ [3,4,4] ++
  List.replicate 31 5 ++ [6,11,7] ++ List.replicate 265 8 ++
  List.replicate 91 9 ++ List.replicate 3 10

/-- The vertical face is exact. Use the two coordinate axes for its cone
so there is no outward rounding error from an irrational determinant. -/
def outerTest (k : Nat) (p : ExactPlane) : Bool :=
  if k = 11 then testCone p (uIv, HALF_IV) ((ZERO_IV,ONE_IV), ONE_IV)
  else outerPiece k p

def outerPairs : List (ExactPlane × Nat) :=
  ((planes499.take 346) ++ (planes499.drop 405)).zip outerTags

def upperPairs : List (ExactPlane × Joint) :=
  ((planes499.drop 346).take 59).zip jointList

theorem split499 :
    planes499 = (outerPairs.map Prod.fst).take 346 ++ upperPairs.map Prod.fst ++
      (outerPairs.map Prod.fst).drop 346 := by decide +kernel

theorem outer_ok : outerPairs.all (fun a => outerTest a.2 a.1) = true := by decide +kernel
theorem single_ok : upperPairs.all (fun a => testSingle a.1) = true := by decide +kernel
theorem joint_ok : upperPairs.all (fun a => testJoint a.1 a.2) = true := by decide +kernel

end C13b.ZG
"""
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("--write", action="store_true", help="Regenerate EdgeData.lean")
if parser.parse_args().write:
    out.write_text(source, encoding='utf8', newline='\n')
elif out.read_text('utf8') != source:
    raise ValueError('Generated certificates differ from the checked file')
print(json.dumps({'matching_joint_certificates':len(trials), 'zero_based_indices':[346,404],
                  'estimate_for_coefficient_search_only':str(min(t for _,t in trials))}, indent=2))
