module

public import Extension4854.UCap
public import Extension4854.UCheck

@[expose] public section

namespace C13b

set_option maxRecDepth 14000
set_option maxHeartbeats 3000000

/-- The small-kernel tests reduce to the checks used in the geometric proof. -/
theorem certified_list_universal {ps : List ExactPlane} (h : UCheck.Ready ps) :
    IsConvexUniversalCover (exactPolySet ps) := by
  apply ZG.Fine.universal_cover
  intro p hp
  rcases h p hp with ⟨k,hk⟩ | ⟨j,hs,hj⟩
  · exact Or.inl ⟨k,hk⟩
  · exact Or.inr ⟨j,hs,hj⟩

theorem closedCertified (ps : List ExactPlane) : IsClosed (exactPolySet ps) := by
  have e : exactPolySet ps = ⋂ p ∈ ps, exactPlaneSet p := by
    ext x
    simp only [exactPolySet, Set.mem_ofPred_eq, Set.mem_iInter]
  rw [e]
  refine isClosed_iInter fun p => isClosed_iInter fun _ => ?_
  have h : Continuous (fun z : Plane => dot2 (planeVec p) z) :=
    (continuous_const.mul Complex.continuous_re).add (continuous_const.mul Complex.continuous_im)
  exact isClosed_le h continuous_const

end C13b
