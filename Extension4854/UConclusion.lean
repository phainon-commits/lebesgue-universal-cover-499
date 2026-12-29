module

public import Extension4854.UBridge
public import Extension4854.UArea
public import Extension4854.UCalc
public import LebesgueCover.Original

/-!
# A certified rational universal cover

All coordinates and the comparison target are rational. Isometries may include
reflections. No compactness or measurability hypotheses are made on test sets.
-/

@[expose] public section
open MeasureTheory
open scoped ENNReal

namespace C13b

open UCheck

theorem universal_cover_4854 : IsConvexUniversalCover (exactPolySet planes4854) :=
  certified_list_universal planes4854_ready

theorem volume_4854_lt :
    volume (exactPolySet planes4854) < ENNReal.ofReal (0.844080985481988250776728067498377050139070577582 : ℝ) := by
  rw [show (0.844080985481988250776728067498377050139070577582 : ℝ) =
      844080985481988250776728067498377050139070577582 / 1000000000000000000000000000000000000000000000000 by norm_num]
  exact exactPoly_volume_lt_fraction area4854

theorem polygon4854_raw :
    Convex ℝ (exactPolySet planes4854) ∧
    (∀ S : Set ℂ, (∀ x ∈ S, ∀ y ∈ S, dist x y ≤ 1) →
        ∃ g : ℂ ≃ᵢ ℂ, g '' S ⊆ exactPolySet planes4854) ∧
    volume (exactPolySet planes4854) < ENNReal.ofReal (0.844080985481988250776728067498377050139070577582 : ℝ) :=
  ⟨universal_cover_4854.1,universal_cover_4854.2,volume_4854_lt⟩

theorem lebesgue_4854_lt :
    lebesgueUniversalCoverConst < ENNReal.ofReal (0.844080985481988250776728067498377050139070577582 : ℝ) :=
  lt_of_le_of_lt (lebesgueUniversalCoverConst_le_of_cover universal_cover_4854) volume_4854_lt

theorem lebesgue_4854_from_definition :
    sInf {a : ℝ≥0∞ | ∃ K : Set ℂ,
      (Convex ℝ K ∧ (∀ S : Set ℂ, (∀ x ∈ S, ∀ y ∈ S, dist x y ≤ 1) →
        ∃ g : ℂ ≃ᵢ ℂ, g '' S ⊆ K)) ∧ volume K = a}
    < ENNReal.ofReal (0.844080985481988250776728067498377050139070577582 : ℝ) := lebesgue_4854_lt

theorem lebesgue_4854_real :
    sInf {a : ℝ | 0 ≤ a ∧ ∃ K : Set ℂ,
      (Convex ℝ K ∧ ∀ S : Set ℂ, (∀ x ∈ S, ∀ y ∈ S, dist x y ≤ 1) →
        ∃ g : ℂ ≃ᵢ ℂ, g '' S ⊆ K) ∧ volume K = ENNReal.ofReal a}
    < (0.844080985481988250776728067498377050139070577582 : ℝ) := by
  change sInf finiteCoverAreas < (0.844080985481988250776728067498377050139070577582 : ℝ)
  by_contra hn
  have hu := ENNReal.ofReal_le_ofReal (le_of_not_gt hn)
  rw [ofReal_real_inf_eq] at hu
  exact (not_lt_of_ge hu) lebesgue_4854_from_definition


theorem polygon4854_ediam :
    Convex ℝ (exactPolySet planes4854) ∧
    (∀ S : Set ℂ, Metric.ediam S ≤ 1 →
      ∃ g : ℂ ≃ᵢ ℂ, g '' S ⊆ exactPolySet planes4854) ∧
    volume (exactPolySet planes4854) < ENNReal.ofReal (0.844080985481988250776728067498377050139070577582 : ℝ) :=
  ⟨polygon4854_raw.1, fun S h => polygon4854_raw.2.1 S ((hasUnitDiameter_iff_ediam_le S).mpr h),
    polygon4854_raw.2.2⟩

theorem polygon4854_euclidean :
    let E := EuclideanSpace ℝ (Fin 2)
    let K := Complex.orthonormalBasisOneI.repr.symm ⁻¹' (exactPolySet planes4854)
    Convex ℝ K ∧ (∀ S : Set E, Metric.ediam S ≤ 1 → ∃ g : E ≃ᵢ E, g '' S ⊆ K) ∧
      volume K < ENNReal.ofReal (0.844080985481988250776728067498377050139070577582 : ℝ) := by
  let e : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] ℂ := Complex.orthonormalBasisOneI.repr.symm
  refine ⟨polygon4854_ediam.1.linear_preimage e.toLinearEquiv.toLinearMap, ?_, ?_⟩
  · intro S hS
    obtain ⟨g,hg⟩ := polygon4854_ediam.2.1 (e '' S) ((e.isometry.ediam_image S).trans_le hS)
    refine ⟨(e.toIsometryEquiv.trans g).trans e.symm.toIsometryEquiv, ?_⟩
    rintro _ ⟨x,hx,rfl⟩
    change e (e.symm (g (e x))) ∈ exactPolySet planes4854
    rw [e.apply_symm_apply]
    exact hg ⟨e x, ⟨x,hx,rfl⟩, rfl⟩
  · exact lt_of_eq_of_lt
      (e.measurePreserving.measure_preimage (closedCertified planes4854).measurableSet.nullMeasurableSet)
      volume_4854_lt

theorem lebesgue_4854_euclidean :
    sInf {a : ℝ≥0∞ | ∃ K : Set (EuclideanSpace ℝ (Fin 2)), Convex ℝ K ∧
      (∀ S : Set (EuclideanSpace ℝ (Fin 2)), Metric.ediam S ≤ 1 →
        ∃ g : EuclideanSpace ℝ (Fin 2) ≃ᵢ EuclideanSpace ℝ (Fin 2), g '' S ⊆ K) ∧
      volume K = a}
    < ENNReal.ofReal (0.844080985481988250776728067498377050139070577582 : ℝ) := by
  obtain ⟨hconv,huniv,harea⟩ := polygon4854_euclidean
  refine lt_of_le_of_lt ?_ harea
  exact csInf_le (OrderBot.bddBelow _) ⟨_,hconv,huniv,rfl⟩

end C13b
