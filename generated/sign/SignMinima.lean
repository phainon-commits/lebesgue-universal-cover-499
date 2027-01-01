import SignPage00
import SignPage01
import SignPage02
import SignPage03
import SignPage04
import SignPage05
import SignPage06

namespace SignCube
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 30000000

theorem patchNodeLLL_ok : Lower patchNodeLLL patchMin :=
  fork (p := patchNodeLLL) 16 patchNodeLLLL_ok patchNodeLLLR_ok
theorem patchNodeLLRL_ok : Lower patchNodeLLRL patchMin :=
  fork (p := patchNodeLLRL) 16 patchNodeLLRLL_ok patchNodeLLRLR_ok
theorem patchNodeLLR_ok : Lower patchNodeLLR patchMin :=
  fork (p := patchNodeLLR) 32 patchNodeLLRL_ok patchNodeLLRR_ok
theorem patchNodeLL_ok : Lower patchNodeLL patchMin :=
  fork (p := patchNodeLL) 4096 patchNodeLLL_ok patchNodeLLR_ok
theorem patchNodeLRLLLRLR_ok : Lower patchNodeLRLLLRLR patchMin :=
  fork (p := patchNodeLRLLLRLR) 33554432 patchNodeLRLLLRLRL_ok patchNodeLRLLLRLRR_ok
theorem patchNodeLRLLLRL_ok : Lower patchNodeLRLLLRL patchMin :=
  fork (p := patchNodeLRLLLRL) 16 patchNodeLRLLLRLL_ok patchNodeLRLLLRLR_ok
theorem patchNodeLRLLLR_ok : Lower patchNodeLRLLLR patchMin :=
  fork (p := patchNodeLRLLLR) 131072 patchNodeLRLLLRL_ok patchNodeLRLLLRR_ok
theorem patchNodeLRLLL_ok : Lower patchNodeLRLLL patchMin :=
  fork (p := patchNodeLRLLL) 8388608 patchNodeLRLLLL_ok patchNodeLRLLLR_ok
theorem patchNodeLRLLR_ok : Lower patchNodeLRLLR patchMin :=
  fork (p := patchNodeLRLLR) 8388608 patchNodeLRLLRL_ok patchNodeLRLLRR_ok
theorem patchNodeLRLL_ok : Lower patchNodeLRLL patchMin :=
  fork (p := patchNodeLRLL) 32768 patchNodeLRLLL_ok patchNodeLRLLR_ok
theorem patchNodeLRLRR_ok : Lower patchNodeLRLRR patchMin :=
  fork (p := patchNodeLRLRR) 16 patchNodeLRLRRL_ok patchNodeLRLRRR_ok
theorem patchNodeLRLR_ok : Lower patchNodeLRLR patchMin :=
  fork (p := patchNodeLRLR) 8388608 patchNodeLRLRL_ok patchNodeLRLRR_ok
theorem patchNodeLRL_ok : Lower patchNodeLRL patchMin :=
  fork (p := patchNodeLRL) 32 patchNodeLRLL_ok patchNodeLRLR_ok
theorem patchNodeLRRLL_ok : Lower patchNodeLRRLL patchMin :=
  fork (p := patchNodeLRRLL) 8388608 patchNodeLRRLLL_ok patchNodeLRRLLR_ok
theorem patchNodeLRRLRL_ok : Lower patchNodeLRRLRL patchMin :=
  fork (p := patchNodeLRRLRL) 32768 patchNodeLRRLRLL_ok patchNodeLRRLRLR_ok
theorem patchNodeLRRLR_ok : Lower patchNodeLRRLR patchMin :=
  fork (p := patchNodeLRRLR) 33554432 patchNodeLRRLRL_ok patchNodeLRRLRR_ok
theorem patchNodeLRRL_ok : Lower patchNodeLRRL patchMin :=
  fork (p := patchNodeLRRL) 16 patchNodeLRRLL_ok patchNodeLRRLR_ok
theorem patchNodeLRR_ok : Lower patchNodeLRR patchMin :=
  fork (p := patchNodeLRR) 2097152 patchNodeLRRL_ok patchNodeLRRR_ok
theorem patchNodeLR_ok : Lower patchNodeLR patchMin :=
  fork (p := patchNodeLR) 65536 patchNodeLRL_ok patchNodeLRR_ok
theorem patchNodeL_ok : Lower patchNodeL patchMin :=
  fork (p := patchNodeL) 512 patchNodeLL_ok patchNodeLR_ok
theorem patchNodeRRRR_ok : Lower patchNodeRRRR patchMin :=
  fork (p := patchNodeRRRR) 32768 patchNodeRRRRL_ok patchNodeRRRRR_ok
theorem patchNodeRRR_ok : Lower patchNodeRRR patchMin :=
  fork (p := patchNodeRRR) 1048576 patchNodeRRRL_ok patchNodeRRRR_ok
theorem patchNodeRR_ok : Lower patchNodeRR patchMin :=
  fork (p := patchNodeRR) 131072 patchNodeRRL_ok patchNodeRRR_ok
theorem patchNodeR_ok : Lower patchNodeR patchMin :=
  fork (p := patchNodeR) 8388608 patchNodeRL_ok patchNodeRR_ok
theorem patchNode_ok : Lower patchNode patchMin :=
  fork (p := patchNode) 134217728 patchNodeL_ok patchNodeR_ok

theorem patch_exact : Minimum patchRows 267187232 patchMin :=
  attained patchNode_ok (by decide +kernel)

theorem patch_quotient :
    numerator patchRows 2147483648 (flags 267187232) = 60445627354288855 ∧
      ∀ x, 60445627354288855 ≤ numerator patchRows 2147483648 x :=
  numerator_min (w := 2147483648) (n := 60445627354288855) patch_exact (by decide +kernel) (by decide +kernel)

theorem patch_required (x : Assignment) :
    60445512758990871 + 114595297984 ≤ numerator patchRows 2147483648 x :=
  Int.le_trans (by decide : (60445512758990871 : Int) + 114595297984 ≤ 60445627354288855) (patch_quotient.2 x)

theorem patch_remainder :
    0 < divisor 2147483648 ∧ patchMin * Q = 60445627354288855 * divisor 2147483648 + 1203152245007478159778499131801613086238697901464956519150585067357607211731477395947033534470055171051436138885330441974983378686548533719675259771885607488463575013311154212422488357176065618008342528 ∧
    0 ≤ (1203152245007478159778499131801613086238697901464956519150585067357607211731477395947033534470055171051436138885330441974983378686548533719675259771885607488463575013311154212422488357176065618008342528 : Int) ∧ (1203152245007478159778499131801613086238697901464956519150585067357607211731477395947033534470055171051436138885330441974983378686548533719675259771885607488463575013311154212422488357176065618008342528 : Int) < divisor 2147483648 := by decide +kernel

#print patchMin
#check patch_exact
#check patch_quotient
#check patch_required
#print axioms patch_exact
#print axioms patch_quotient
#print axioms patch_required
#print axioms patch_remainder



theorem retained_exact : Minimum retainedRows 382000 retainedMin :=
  attained retainedNode_ok (by decide +kernel)

theorem retained_quotient :
    numerator retainedRows 29149543 (flags 382000) = 60445512796291412 ∧
      ∀ x, 60445512796291412 ≤ numerator retainedRows 29149543 x :=
  numerator_min (w := 29149543) (n := 60445512796291412) retained_exact (by decide +kernel) (by decide +kernel)

theorem retained_required (x : Assignment) :
    60445512796287150 + 4262 ≤ numerator retainedRows 29149543 x :=
  Int.le_trans (by decide : (60445512796287150 : Int) + 4262 ≤ 60445512796291412) (retained_quotient.2 x)

theorem retained_remainder :
    0 < divisor 29149543 ∧ retainedMin * Q = 60445512796291412 * divisor 29149543 + 3762907244846174777316559030159405863924026157562926391389387086788123922028845527349192004059491299756874023874628532411494065035539935228022164318403401475539573514369436155825519485984652048465920 ∧
    0 ≤ (3762907244846174777316559030159405863924026157562926391389387086788123922028845527349192004059491299756874023874628532411494065035539935228022164318403401475539573514369436155825519485984652048465920 : Int) ∧ (3762907244846174777316559030159405863924026157562926391389387086788123922028845527349192004059491299756874023874628532411494065035539935228022164318403401475539573514369436155825519485984652048465920 : Int) < divisor 29149543 := by decide +kernel

#print retainedMin
#check retained_exact
#check retained_quotient
#check retained_required
#print axioms retained_exact
#print axioms retained_quotient
#print axioms retained_required
#print axioms retained_remainder

#print polynomial
#print decode
#print flags
#print Minimum
#print numerator
#print divisor
#print F2
#print Q
end SignCube
