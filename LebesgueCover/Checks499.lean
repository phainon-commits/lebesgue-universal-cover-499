module

public import LebesgueCover.EdgeData

/-! Positive and negative controls for the actual edge and area checkers. -/

@[expose] public section

namespace C13b.ZG

set_option maxRecDepth 12000
set_option maxHeartbeats 3000000

def p346 : ExactPlane := (planes499.drop 346).headD (0,0,0)
def j346 : Joint :=
  jointList.headD ((0,0),(0,0),(0,0),(0,0),(0,0),0)
def badOffset : ExactPlane := (p346.1,p346.2.1,0)
def badMultiplier : Joint :=
  let (n,m,s,t,v,_) := j346
  (n,m,s,t,v,-1)

theorem split499_lengths : outerPairs.length = 440 ∧ upperPairs.length = 59 ∧
    jointList.length = 59 ∧ outerTags.length = 440 := by decide +kernel

/-- At exact equality the cone with an irrational determinant is too coarse. -/
theorem right_edge_control :
    let p := (planes499.drop 79).headD (0,0,0)
    outerPiece 7 p = false ∧ outerTest 11 p = true := by decide +kernel

theorem check_valid_upper : testSingle p346 = true ∧ testJoint p346 j346 = true := by
  decide +kernel

theorem reject_offset :
    testJoint badOffset j346 = false ∧ testSingle badOffset = false := by decide +kernel

theorem reject_multiplier : testJoint p346 badMultiplier = false := by decide +kernel

theorem reject_reversal : checkKPolyArea 0 79 346 planes499.reverse = false := by
  decide +kernel

end C13b.ZG
