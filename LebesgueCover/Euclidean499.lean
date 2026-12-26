module

public import LebesgueCover.Witness499

/-!
## Explicit transfer to the two-dimensional real Euclidean space

We use the inverse orthonormal-basis coordinates to carry the polygon to
the coordinate plane. Conjugating a placement by this linear isometry
preserves the diameter bound and the quantification over arbitrary sets.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace C13b

/-- The very same compact witness in Cartesian coordinates, with its exact area. -/
theorem polygon499_euclidean :
    let E := EuclideanSpace ℝ (Fin 2)
    let K := Complex.orthonormalBasisOneI.repr.symm ⁻¹' (exactPolySet planes499)
    IsCompact K ∧ Convex ℝ K ∧
    (∀ S : Set E, Metric.ediam S ≤ 1 → ∃ g : E ≃ᵢ E, g '' S ⊆ K) ∧
    volume K = ENNReal.ofReal (0.8440809897845414473363945 : ℝ) := by
  let e : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] ℂ := Complex.orthonormalBasisOneI.repr.symm
  have hc : IsCompact (exactPolySet planes499) := by
    rw [hull499_eq]
    exact (vertices499.finite_toSet.image point499).isCompact_convexHull ℝ
  refine ⟨e.toHomeomorph.isCompact_preimage.mpr hc,
    polygon499_ediam.1.linear_preimage e.toLinearEquiv.toLinearMap, ?_, ?_⟩
  · intro S hS
    obtain ⟨g,hg⟩ := polygon499_ediam.2.1 (e '' S) ((e.isometry.ediam_image S).trans_le hS)
    refine ⟨(e.toIsometryEquiv.trans g).trans e.symm.toIsometryEquiv, ?_⟩
    rintro _ ⟨x,hx,rfl⟩
    change e (e.symm (g (e x))) ∈ exactPolySet planes499
    rw [e.apply_symm_apply]
    exact hg ⟨e x, ⟨x,hx,rfl⟩, rfl⟩
  · exact (e.measurePreserving.measure_preimage hc.measurableSet.nullMeasurableSet).trans
      area499_decimal

/-- Original infimum in the Euclidean coordinate plane. -/
theorem lebesgue_499_euclidean :
    sInf {a : ℝ≥0∞ | ∃ K : Set (EuclideanSpace ℝ (Fin 2)), Convex ℝ K ∧
      (∀ S : Set (EuclideanSpace ℝ (Fin 2)), Metric.ediam S ≤ 1 →
        ∃ g : EuclideanSpace ℝ (Fin 2) ≃ᵢ EuclideanSpace ℝ (Fin 2), g '' S ⊆ K) ∧
      volume K = a}
    < ENNReal.ofReal (0.84408099 : ℝ) := by
  obtain ⟨_,hconv,huniv,harea⟩ := polygon499_euclidean
  refine lt_of_le_of_lt ?_ lebesgue_499_sharp_witness.2
  exact csInf_le (OrderBot.bddBelow _) ⟨_,hconv,huniv,harea⟩

end C13b
