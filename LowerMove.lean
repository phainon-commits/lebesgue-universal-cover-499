import LowerPoses
import LowerTurns
import Mathlib.Analysis.Normed.Affine.MazurUlam
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Moving the entire cover

Preimages under Euclidean isometries preserve outer volume, so no
regularity of the unknown convex set is imposed here.
-/

open MeasureTheory

namespace C13b.LowerMove

open C13b.LowerTrials C13b.LowerTurns C13b.LowerMirrors C13b.LowerRigid
open C13b.LowerPoses C13b.LowerEvidence C13b.Lower838850

theorem convex_pre (g : Plane ≃ᵢ Plane) {K : Set Plane} (hK : Convex ℝ K) :
    Convex ℝ (g ⁻¹' K) :=
  hK.affine_preimage g.toRealAffineIsometryEquiv.toAffineEquiv.toAffineMap

theorem volume_pre (g : Plane ≃ᵢ Plane) (K : Set Plane) :
    volume (g ⁻¹' K) = volume K := by
  let f := g.toRealLinearIsometryEquiv
  have e : g ⁻¹' K = f ⁻¹' ((fun z => z + g 0) ⁻¹' K) := by
    ext x
    change g x ∈ K ↔ g.toRealLinearIsometryEquiv x + g 0 ∈ K
    rw [IsometryEquiv.toRealLinearIsometryEquiv_apply, sub_add_cancel]
  rw [e, f.measurePreserving.measure_preimage_emb f.toHomeomorph.measurableEmbedding,
    measure_preimage_add_right]

theorem move_data {S K : Set Plane} (h : volume S = volume K)
    (d : LocalData S) : Nonempty (LocalData K) := by
  refine ⟨⟨d.actual, d.closeOffset, d.boundedCommon, d.boundedExtra, d.feasible,
    d.realized, ?_⟩⟩
  rw [← h]
  exact d.trees

/-- A single orthogonal frame, reflecting just when the signed residual
    angle is negative. The translations are dealt with separately. -/
noncomputable def frame (γ δ : ℝ) : Plane ≃ᵢ Plane :=
  if 0 ≤ δ then rotIso γ else (reflIso 0).trans (rotIso γ)

theorem frame_zero (γ δ : ℝ) : frame γ δ 0 = 0 := by
  unfold frame
  split
  · rw [rotIso_apply, mul_zero]
  · change rotIso γ (reflIso 0 0) = 0
    simp

theorem frame_first (γ δ : ℝ) (z : Plane) (hz : z ∈ regular 0) :
    frame γ δ z ∈ rotIso γ '' regular 0 := by
  unfold frame
  split
  · exact ⟨z, hz, rfl⟩
  · exact ⟨reflIso 0 z, regular_mirror _ z hz, rfl⟩

theorem frame_second (γ δ : ℝ) (z : Plane) (hz : z ∈ regular 1) :
    frame γ δ (rotIso |δ| z) ∈ rotIso (γ + δ) '' regular 1 := by
  unfold frame
  split
  next h =>
    refine ⟨z, hz, ?_⟩
    rw [abs_of_nonneg h, rot_add]
  next h =>
    refine ⟨reflIso 0 z, regular_mirror _ z hz, ?_⟩
    change rotIso (γ + δ) (reflIso 0 z) = rotIso γ (reflIso 0 (rotIso |δ| z))
    rw [abs_of_neg (lt_of_not_ge h), rot_add, rev_rot, neg_neg]

theorem choose_frame (a b : ℝ) :
    ∃ (ρ : Plane ≃ᵢ Plane) (r : ℝ), ρ 0 = 0 ∧ 0 ≤ r ∧ r ≤ Real.pi / 15 ∧
      (∀ z ∈ regular 0, ρ z ∈ rotIso a '' regular 0) ∧
      (∀ z ∈ regular 1, ρ (rotIso r z) ∈ rotIso b '' regular 1) := by
  obtain ⟨γ, δ, hs, ha, hb⟩ := joint_angles a b
  refine ⟨frame γ δ, |δ|, frame_zero γ δ, abs_nonneg _, hs, ?_, ?_⟩
  · intro z hz
    obtain ⟨y, hy, he⟩ := frame_first γ δ z hz
    rw [← he]
    exact ha y hy
  · intro z hz
    obtain ⟨y, hy, he⟩ := frame_second γ δ z hz
    rw [← he]
    exact hb y hy

theorem carry_slot (ρ : Plane ≃ᵢ Plane) (hρ : ρ 0 = 0) (j : Fin 24) (a : ℝ) :
    ∃ α : ℝ, 0 ≤ α ∧ α < period j ∧
      ∀ z ∈ tests j, ρ (rotIso α z) ∈ rotIso a '' tests j := by
  let f := (rotIso a).trans ρ.symm
  have h₀ : f 0 = 0 := by
    apply ρ.injective
    change ρ (ρ.symm (rotIso a 0)) = ρ 0
    rw [ρ.apply_symm_apply, hρ, rotIso_apply, mul_zero]
  obtain ⟨b, hb⟩ := mirror_tests j
  obtain ⟨s, hs⟩ := direct_image f (tests j) b hb
  obtain ⟨α, hl, hu, hα⟩ := short_pose j s
  refine ⟨α, hl, hu, ?_⟩
  intro z hz
  obtain ⟨y, hy, he⟩ := hα z hz
  obtain ⟨x, hx, h⟩ := hs y hy
  rw [h₀, add_zero, he] at h
  refine ⟨x, hx, ?_⟩
  rw [← h]
  change rotIso a x = ρ (ρ.symm (rotIso a x))
  rw [ρ.apply_symm_apply]

theorem rebase (ρ : Plane ≃ᵢ Plane) (hρ : ρ 0 = 0) (p t z : Plane) :
    ρ (z + ρ.symm (t - p)) + p = ρ z + t := by
  let f := ρ.toRealLinearIsometryEquivOfMapZero hρ
  have h : ρ (z + ρ.symm (t - p)) = ρ z + ρ (ρ.symm (t - p)) :=
    map_add f _ _
  rw [h, ρ.apply_symm_apply, add_assoc, sub_add_cancel]

end C13b.LowerMove

#print axioms C13b.LowerMove.convex_pre
#print axioms C13b.LowerMove.volume_pre
#print axioms C13b.LowerMove.move_data
#print axioms C13b.LowerMove.frame_zero
#print axioms C13b.LowerMove.frame_first
#print axioms C13b.LowerMove.frame_second
#print axioms C13b.LowerMove.choose_frame
#print axioms C13b.LowerMove.carry_slot
#print axioms C13b.LowerMove.rebase
#check C13b.LowerMove.choose_frame
