module

public import LebesgueCover.Original
public import LebesgueCover.ExactArea499

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace C13b

lemma vertexAt499_in_polygon (i : Fin 499) : vertexAt499 i ∈ exactPolySet planes499 := by
  rw [hull499_eq]
  exact vertexAt499_mem_hull i

lemma normal499_le (i : Fin 499) (z : Plane) (hz : z ∈ exactPolySet planes499) :
    dot2 (normal499 i) z ≤ 1 :=
  fanNormal_le _ _ _ (crossPos499 i)
    ((mem_exactPlaneSet_edgePlane499 _ _ _).mp (hz _ (edgeGridMem499 i)))

lemma normal499_incident (i : Fin 499) :
    dot2 (normal499 i) (vertexAt499 i) = 1 ∧
    dot2 (normal499 i) (vertexAt499 (next499 i)) = 1 := by
  unfold normal499
  rw [fanNormal_eq _ _ _ (crossPos499 i), fanNormal_eq _ _ _ (crossPos499 i),
    sub_self, cross2_self]
  simp

private lemma two_dot_unique {u v a b : Plane} (hp : 0 < cross2 a b)
    (ha : dot2 u a = dot2 v a) (hb : dot2 u b = dot2 v b) : u = v := by
  simp only [dot2_apply] at ha hb
  apply Complex.ext
  · have hz : cross2 a b * (u.re - v.re) = 0 := by
      rw [cross2_apply]
      linear_combination b.im * ha - a.im * hb
    exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left hp.ne')
  · have hz : cross2 a b * (u.im - v.im) = 0 := by
      rw [cross2_apply]
      linear_combination a.re * hb - b.re * ha
    exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left hp.ne')

/-- Each of the 499 nondegenerate edges has a point strictly inside all other
supporting half-planes, so no two indices describe the same face. -/
theorem polygon499_edges (i : Fin 499) :
    vertexAt499 i ≠ vertexAt499 (next499 i) ∧
    segment ℝ (vertexAt499 i) (vertexAt499 (next499 i)) ⊆ exactPolySet planes499 ∧
    ∃ z ∈ segment ℝ (vertexAt499 i) (vertexAt499 (next499 i)),
      dot2 (normal499 i) z = 1 ∧ ∀ j, j ≠ i → dot2 (normal499 j) z < 1 := by
  have ha := vertexAt499_in_polygon i
  have hb := vertexAt499_in_polygon (next499 i)
  obtain ⟨hia,hib⟩ := normal499_incident i
  refine ⟨?_, polygon499_witness.1.1.segment_subset ha hb, ?_⟩
  · intro he
    have hp := crossPos499 i
    rw [he,cross2_self] at hp
    exact lt_irrefl _ hp
  · refine ⟨(1/2 : ℝ) • vertexAt499 i + (1/2 : ℝ) • vertexAt499 (next499 i),
      ⟨1/2,1/2,by norm_num,by norm_num,by norm_num,rfl⟩,?_,?_⟩
    · rw [dot2_add_right,dot2_smul_right,dot2_smul_right,hia,hib]
      norm_num
    · intro j hji
      rw [dot2_add_right,dot2_smul_right,dot2_smul_right]
      have hja := normal499_le j _ ha
      have hjb := normal499_le j _ hb
      by_contra hn
      apply hji
      apply normal499_injective
      exact two_dot_unique (crossPos499 i) (by linarith only [hia,hja,hjb,hn])
        (by linarith only [hib,hja,hjb,hn])

/-- The original rational vertex list itself is a compact convex universal
cover, with its exact Lebesgue area. -/
theorem polygon499_vertices :
    let K := convexHull ℝ (point499 '' {v | v ∈ vertices499})
    vertices499.length = 499 ∧ IsCompact K ∧ Convex ℝ K ∧
    (∀ S : Set ℂ, Metric.ediam S ≤ 1 → ∃ g : ℂ ≃ᵢ ℂ, g '' S ⊆ K) ∧
    volume K = ENNReal.ofReal (0.8440809897845414473363945 : ℝ) := by
  dsimp only
  refine ⟨vertices499_length,
    ((vertices499.finite_toSet.image point499).isCompact_convexHull ℝ),?_⟩
  rw [← hull499_eq]
  exact ⟨polygon499_ediam.1,polygon499_ediam.2.1,area499_decimal⟩

theorem lebesgue_499_sharp_witness :
    lebesgueUniversalCoverConst ≤ ENNReal.ofReal (0.8440809897845414473363945 : ℝ) ∧
    ENNReal.ofReal (0.8440809897845414473363945 : ℝ) < ENNReal.ofReal (0.84408099 : ℝ) := by
  rw [← area499_decimal]
  exact ⟨lebesgueUniversalCoverConst_le_of_cover polygon499_witness.1, polygon499_raw.2.2⟩

end C13b
