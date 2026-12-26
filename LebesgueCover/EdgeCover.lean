/- Adapted from G. Du's C_13b upper-bound formalization (Apache-2.0).
   Modified for the three-orientation rational 499-gon. See NOTICE. -/
module

public import LebesgueCover.EdgeData

@[expose] public section

open Set Real Complex

namespace C13b.ZG

set_option maxHeartbeats 1300000
set_option maxRecDepth 6000


/-- A generic obstruction. Each candidate must pass both independent tests. -/
def LeavesTop (M : Set Plane) : Prop :=
  ∃ p : ExactPlane, ∃ j : Joint, testSingle p = true ∧ testJoint p j = true ∧ ¬ M ⊆ exactPlaneSet p

lemma Trimmed.outer_checked {M : Set Plane} {d b c : ℝ} (h : Trimmed M d b c)
    (hL : ¬ LeavesLL M) (k : Nat) {p : ExactPlane} (hp : outerTest k p = true) :
    M ⊆ exactPlaneSet p := by
  unfold outerTest at hp
  split at hp
  · have hY : Guarded M ((ZERO_IV,ONE_IV),ONE_IV) := by
      refine ⟨⟨0,1⟩,1,⟨inIv_zero,inIv_one⟩,inIv_one,?_⟩
      intro z hz
      have hi := (abs_le.mp (regHex_abs_re_im (h.hex hz)).2).2
      simp only [dot2_apply, zero_mul, one_mul, zero_add]
      linarith only [hi]
    exact (hex_u_guard h.hex).cone hY hp
  · exact h.outer hL k hp

private lemma of_partition {M : Set Plane} {d b c : ℝ} (h : Trimmed M d b c)
    (hLL : ¬ LeavesLL M) (hTop : ¬ LeavesTop M)
    (ps : List ExactPlane) (op : List (ExactPlane × Nat)) (up : List (ExactPlane × Joint))
    (split : ps = (op.map Prod.fst).take 346 ++ up.map Prod.fst ++ (op.map Prod.fst).drop 346)
    (ho : op.all (fun a => outerTest a.2 a.1) = true)
    (hs : up.all (fun a => testSingle a.1) = true)
    (hj : up.all (fun a => testJoint a.1 a.2) = true) : M ⊆ exactPolySet ps := by
  have outer : ∀ p ∈ op.map Prod.fst, M ⊆ exactPlaneSet p := by
    intro p hp
    obtain ⟨⟨e,k⟩,he,rfl⟩ := List.mem_map.mp hp
    exact h.outer_checked hLL k (List.all_eq_true.mp ho (e,k) he)
  have upper : ∀ p ∈ up.map Prod.fst, M ⊆ exactPlaneSet p := by
    intro p hp
    obtain ⟨⟨e,j⟩,he,rfl⟩ := List.mem_map.mp hp
    exact Classical.byContradiction fun hn => hTop ⟨e,j,List.all_eq_true.mp hs (e,j) he,
      List.all_eq_true.mp hj (e,j) he,hn⟩
  intro z hz p hp
  rw [split] at hp
  simp only [List.mem_append] at hp
  rcases hp with (h1|h2)|h3
  · exact outer p (List.mem_of_mem_take h1) hz
  · exact upper p h2 hz
  · exact outer p (List.mem_of_mem_drop h3) hz

lemma covered_of_no_exit {M : Set Plane} (hM : IsOrbiform M) (hsub : M ⊆ regHex)
    (hCp : hAng M (-Real.pi / 6 + σ_R) ≤ 1 / 2)
    (hEp : hAng M (-5 * Real.pi / 6 + σ_R) ≤ 1 / 2)
    (hLL : ¬ LeavesLL M) (hTop : ¬ LeavesTop M) : M ⊆ exactPolySet planes499 := by
  obtain ⟨d,b,c,hC⟩ := HexContacts.exist hM hsub
  have h := trimmed_of_cuts hM hsub hC hCp hEp
  exact of_partition h hLL hTop planes499 outerPairs upperPairs split499 outer_ok single_ok joint_ok

lemma LeavesTop.props {M : Set Plane} {d b c : ℝ} (ht : LeavesTop M) (h : Trimmed M d b c) :
    (a_R < c) ∧ (1 / 2 < hAng M (Real.pi / 2 - σ_R)) ∧ bV_R < b ∧
    (b ≤ -bV_R → c ≤ d0_R → LeavesRU M) ∧
    (b ≤ -b0_R → ¬ LeavesRU (reflIso (Real.pi / 3) '' M)) := by
  obtain ⟨p,j,hp,hj,hn⟩ := ht
  simp only [testSingle, Bool.and_eq_true] at hp
  refine ⟨lt_of_not_ge fun hc => hn (h.atQ hc hp.1.1.2),
    lt_of_not_ge fun ha => hn (h.atA ha hp.1.1.1),
    lt_of_not_ge fun hb => hn (h.atV hb hp.1.2), ?_, ?_⟩
  · intro hb hc
    by_contra hno
    exact hn (h.atRU hb hc hno hp.2)
  · intro hb hx
    exact hn (h.joint hb hx hj)

lemma top_conseq {M : Set Plane} (hM : IsOrbiform M) (hsub : M ⊆ regHex)
    (hCp : hAng M (-Real.pi / 6 + σ_R) ≤ 1 / 2)
    (hEp : hAng M (-5 * Real.pi / 6 + σ_R) ≤ 1 / 2)
    (ht : LeavesTop M) :
    1 / 2 < hAng M (-Real.pi / 6 - σ_R) ∧ 1 / 2 < hAng M (Real.pi / 2 - σ_R) := by
  obtain ⟨d,b,c,hC⟩ := HexContacts.exist hM hsub
  have hLc := hC.negW
  obtain ⟨hc_gt,hAm,_⟩ := ht.props (trimmed_of_cuts hM hsub hC hCp hEp)
  have hCm : 1 / 2 < hAng M (-Real.pi / 6 - σ_R) := by
    rw [hAng, ← Cminus_R_eq]
    refine lt_of_lt_of_le ?_ (hM.dot2_le_supportFn _ hLc)
    rw [Cminus_R, dot2_neg_left, dot2_S_R_left, S_R_L]
    have h : -dot2 p_R (M_R c) - dot2 (-p_R) Ma_R = -(c - a_R) * p_R.im := by
      simp only [dot2, M_R, Ma_R, Complex.neg_re, Complex.neg_im]; ring
    rw [dot2_neg_p_Ma] at h; nlinarith only [h, hc_gt, sprague_ineqs.1]

  exact ⟨hCm,hAm⟩

end C13b.ZG
