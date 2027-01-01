import LebesgueCover.Defs
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# Direct placements for a body with a specified mirror line

Subtract g(0) and rotate g(1)-g(0) to the real axis. Distances to 0,
1 and i then determine the isometry, up to complex conjugation.
-/

namespace C13b.LowerRigid

theorem fixed_norm (g : Plane ≃ᵢ Plane) (h₀ : g 0 = 0) (z : Plane) :
    ‖g z‖ = ‖z‖ := by
  simpa only [h₀, dist_zero_right] using g.dist_eq z 0

theorem fixed_dot (g : Plane ≃ᵢ Plane) (h₀ : g 0 = 0) (z w : Plane) :
    dot2 (g z) (g w) = dot2 z w := by
  have hd : ‖g z - g w‖ = ‖z - w‖ := by
    simpa only [dist_eq_norm] using g.dist_eq z w
  have e := norm_sub_sq_dot2 (g z) (g w)
  rw [hd, fixed_norm g h₀ z, fixed_norm g h₀ w, norm_sub_sq_dot2 z w] at e
  linarith only [e]

theorem orientation (g : Plane ≃ᵢ Plane) (h₀ : g 0 = 0) (h₁ : g 1 = 1) :
    (∀ z, g z = z) ∨ (∀ z, g z = starRingEnd ℂ z) := by
  have hre (z : Plane) : (g z).re = z.re := by
    have d := fixed_dot g h₀ z 1
    rw [h₁] at d
    simpa using d
  have him (z : Plane) : (g z).im * (g Complex.I).im = z.im := by
    have d := fixed_dot g h₀ z Complex.I
    simpa only [dot2_apply, hre, Complex.I_re, Complex.I_im, mul_zero,
      zero_add, mul_one] using d
  have e : ((g Complex.I).im - 1) * ((g Complex.I).im + 1) = 0 := by
    have hi := him Complex.I
    rw [Complex.I_im] at hi
    linarith only [hi]
  rcases mul_eq_zero.mp e with ha | ha
  · left
    intro z
    apply Complex.ext
    · exact hre z
    · have hz := him z
      rw [sub_eq_zero.mp ha, mul_one] at hz
      exact hz
  · right
    intro z
    apply Complex.ext
    · simpa using hre z
    · have hb : (g Complex.I).im = -1 := by linarith only [ha]
      have h := him z
      rw [hb] at h
      have hh : (g z).im = -z.im := by linarith only [h]
      simpa using hh

theorem decomposition (g : Plane ≃ᵢ Plane) :
    ∃ θ : ℝ, (∀ z, g z = rotIso θ z + g 0) ∨
      (∀ z, g z = rotIso θ (starRingEnd ℂ z) + g 0) := by
  let u := g 1 - g 0
  have hn : ‖u‖ = 1 := by
    change ‖g 1 - g 0‖ = 1
    rw [← dist_eq_norm, g.dist_eq, dist_zero_right, norm_one]
  let θ := Complex.arg u
  have hu : unitVec θ = u := by
    apply Complex.ext
    · have hh := Complex.norm_mul_cos_arg u
      rw [hn, one_mul] at hh
      exact hh
    · have hh := Complex.norm_mul_sin_arg u
      rw [hn, one_mul] at hh
      exact hh
  let f : Plane ≃ᵢ Plane := (g.trans (transIso (-(g 0)))).trans (rotIso θ).symm
  have hf (z : Plane) : rotIso θ (f z) = g z - g 0 := by
    change rotIso θ ((rotIso θ).symm (g z + -g 0)) = g z - g 0
    rw [IsometryEquiv.apply_symm_apply, sub_eq_add_neg]
  have h₀ : f 0 = 0 := by
    apply (rotIso θ).injective
    rw [hf, sub_self, rotIso_apply, mul_zero]
  have h₁ : f 1 = 1 := by
    apply (rotIso θ).injective
    rw [hf, rotIso_apply, mul_one]
    exact hu.symm
  refine ⟨θ, ?_⟩
  rcases orientation f h₀ h₁ with a | b
  · left
    intro z
    exact sub_eq_iff_eq_add.mp ((hf z).symm.trans (congrArg (rotIso θ) (a z)))
  · right
    intro z
    exact sub_eq_iff_eq_add.mp ((hf z).symm.trans (congrArg (rotIso θ) (b z)))

theorem two_reflections (θ a : ℝ) (z : Plane) :
    rotIso θ (starRingEnd ℂ (reflIso a z)) = rotIso (θ - 2 * a) z := by
  apply Complex.ext <;> simp [unitVec, Real.cos_sub, Real.sin_sub] <;> ring

theorem direct_image (g : Plane ≃ᵢ Plane) (s : Set Plane) (a : ℝ)
    (hm : ∀ z ∈ s, reflIso a z ∈ s) :
    ∃ θ : ℝ, ∀ z ∈ s, rotIso θ z + g 0 ∈ g '' s := by
  obtain ⟨θ, h | h⟩ := decomposition g
  · exact ⟨θ, fun z hz => ⟨z, hz, h z⟩⟩
  · refine ⟨θ - 2 * a, fun z hz => ⟨reflIso a z, hm z hz, ?_⟩⟩
    rw [h, two_reflections]

end C13b.LowerRigid

#print axioms C13b.LowerRigid.fixed_norm
#print axioms C13b.LowerRigid.fixed_dot
#print axioms C13b.LowerRigid.orientation
#print axioms C13b.LowerRigid.decomposition
#print axioms C13b.LowerRigid.two_reflections
#print axioms C13b.LowerRigid.direct_image
#check C13b.LowerRigid.direct_image
