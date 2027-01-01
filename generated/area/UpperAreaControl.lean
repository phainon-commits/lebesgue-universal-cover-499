import UpperAreaProof
namespace UpperArea.Control

set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

def n0 : Line := ⟨2,0,1⟩
def n1 : Line := ⟨0,2,1⟩
def n2 : Line := ⟨-2,0,1⟩
def n3 : Line := ⟨0,-2,1⟩
def left : List Line := [n0,n1]
def right : List Line := [n2,n3]
def square := left ++ right

theorem left_ok : scan ⟨n2,n3⟩ left =
    ⟨⟨n0,n1⟩, 2, 1, 500000000000000000000000000000000002, true⟩ := by decide +kernel
theorem right_ok : scan ⟨n0,n1⟩ right =
    ⟨⟨n2,n3⟩, 2, 0, 500000000000000000000000000000000002, true⟩ := by decide +kernel
theorem exact_report : scan ⟨n2,n3⟩ square =
    ⟨⟨n2,n3⟩, 4, 1, 1000000000000000000000000000000000004, true⟩ :=
  glue left_ok right_ok
theorem square_lt :
    square.length = 4 ∧ Ordered square ∧ shoelace square < (1001 : Rat) / 1000 :=
  certify exact_report (by decide) (by decide +kernel)
theorem reversed : (scan (start square.reverse) square.reverse).accepted = false := by
  decide +kernel
theorem parallel_rows : (scan ⟨n0,n1⟩ [n1]).accepted = false := by decide +kernel
theorem bad_center : (scan ⟨n0,⟨0,2,0⟩⟩ [n2]).accepted = false := by decide +kernel
theorem double_winding : (scan (start (square ++ square)) (square ++ square)).upward = 2 := by
  decide +kernel
theorem bad_cost : scan ⟨n2,n3⟩ square ≠
    ⟨⟨n2,n3⟩, 4, 1, 1000000000000000000000000000000000003, true⟩ := by decide +kernel
theorem bad_bound : ¬ (units 1000000000000000000000000000000000004 < (1 : Rat)) := by
  decide +kernel

#check square_lt
#print axioms square_lt
end UpperArea.Control
