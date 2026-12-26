module

public import LebesgueCover.AutoBounds

@[expose] public section

open Set Real Complex

namespace C13b.ZG

set_option maxHeartbeats 1300000
set_option maxRecDepth 6000


/- The two approximate parameters used here are auxiliary rational cuts.
Their role is certified exclusively by half-plane inequalities. -/
def TNIv : Vec2Iv := v2Sub (meetIv NmbVIv QIv) NmbVIv

lemma TN_in : inVec2 (meetR NmbV_R Q_R - NmbV_R) TNIv :=
  inVec2_sub (inVec2_meet NmbV_in Q_in (by decide +kernel) (by decide +kernel)) NmbV_in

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

lemma Trimmed.atA {M : Set Plane} {d b c : ℝ} (h : Trimmed M d b c)
    (ha : hAng M (Real.pi / 2 - σ_R) ≤ 1 / 2) {p : ExactPlane}
    (hp : testAtA p = true) : M ⊆ exactPlaneSet p := by
  have hh : ∀ z ∈ M, dot2 Aminus_R z ≤ 1 / 2 := by
    intro z hz
    rw [Aminus_R_eq]
    exact (h.orb.dot2_le_supportFn _ hz).trans ha
  exact (half_guard Aminus_in hh).cone (hex_w_guard h.hex) hp

lemma Trimmed.atQ {M : Set Plane} {d b c : ℝ} (h : Trimmed M d b c)
    (hc : c ≤ a_R) {p : ExactPlane} (hp : testAtQ p = true) : M ⊆ exactPlaneSet p := by
  have hN := n_arc h.ctr.negV h.leB a_in
  have hQ := l_arc h.ctr.negW hc a_in
  simp only [testAtQ, Bool.or_eq_true] at hp
  rcases hp with hh | hh
  · exact hQ.mem h.orb hh
  · have h1 := hN.cut h.orb nIN_in (by decide +kernel)
    have h2 := hQ.cut h.orb (inVec2_sub I0_in Q_in) (by decide +kernel)
    exact h1.cone h2 hh

lemma Trimmed.atV {M : Set Plane} {d b c : ℝ} (h : Trimmed M d b c)
    (hb : b ≤ bV_R) {p : ExactPlane} (hp : testAtV p = true) : M ⊆ exactPlaneSet p := by
  have hN := n_arc h.ctr.negV hb bV_in
  have hL := l_arc h.ctr.negW h.leC Da_in
  have h1 := hN.cut h.orb (inVec2_sub V_in NbV_in) (by decide +kernel)
  have h2 := hL.cut h.orb nVG_in (by decide +kernel)
  exact h1.cone h2 hp

lemma Trimmed.atRU {M : Set Plane} {d b c : ℝ} (h : Trimmed M d b c)
    (hb : b ≤ -bV_R) (hc : c ≤ d0_R) (hno : ¬ LeavesRU M)
    {p : ExactPlane} (hp : testAtRU p = true) : M ⊆ exactPlaneSet p := by
  have hN := n_arc h.ctr.negV hb (inIv_neg bV_in)
  have hL := l_arc h.ctr.negW hc d0_in
  have hR : Guarded M (nRUIv,dRUIv) :=
    ⟨nRU_R, dRU_R, nRU_in, dRU_in, fun z hz => le_of_not_gt fun ht => hno ⟨z,hz,ht⟩⟩
  simp only [testAtRU, Bool.or_eq_true] at hp
  rcases hp with (h1 | h2) | h3
  · exact (hN.cut h.orb TN_in (by decide +kernel)).cone hR h1
  · exact hR.cone (hL.cut h.orb pc_in (by decide +kernel)) h2
  · exact hL.mem h.orb h3

end C13b.ZG
