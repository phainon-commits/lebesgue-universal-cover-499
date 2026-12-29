module

public import LebesgueCover.ConstantWidth

@[expose] public section

open Set

namespace C13b.Contact82

/-- The width identity in a possibly non-unit direction. -/
theorem width_eq {M : Set Plane} (hM : IsOrbiform M) (v : Plane) :
    supportFn M v + supportFn M (-v) = ‖v‖ := by
  by_cases hv : v = 0
  · have hz := hM.supportFn_smul (le_refl (0 : ℝ)) (0 : Plane)
    rw [zero_smul, zero_mul] at hz
    rw [hv, neg_zero, hz, zero_add, norm_zero]
  have hn : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
  have hp : 0 ≤ ‖v‖⁻¹ := inv_nonneg.mpr (norm_nonneg v)
  have he : ‖‖v‖⁻¹ • v‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg hp, inv_mul_cancel₀ hn]
  have hw := hM.constant_width he
  rw [← smul_neg, hM.supportFn_smul hp, hM.supportFn_smul hp, ← mul_add] at hw
  have h := congrArg (fun x : ℝ => ‖v‖ * x) hw
  simpa only [← mul_assoc, mul_inv_cancel₀ hn, one_mul, mul_one] using h

/-- Combining two half-planes using the opposite contact in direction t. -/
theorem support_cut {M : Set Plane} (hM : IsOrbiform M)
    {t d : Plane} {b h s : ℝ} (ht : supportFn M t ≤ b)
    (hd : supportFn M d ≤ h) (hs : 0 ≤ s) :
    supportFn M (t + s • d) ≤ ‖t + s • d‖ + b - ‖t‖ + s * h := by
  have hi := hM.supportFn_add_le (-(t + s • d)) (s • d)
  rw [show -(t + s • d) + s • d = -t by abel, hM.supportFn_smul hs] at hi
  linarith only [hi, width_eq hM t, width_eq hM (t + s • d), ht, mul_le_mul_of_nonneg_left hd hs]

def cut (K : Set Plane) (t d : Plane) (b h : ℝ) : Set Plane :=
  {x | x ∈ K ∧ ∀ s : ℝ, 0 ≤ s →
    dot2 (t + s • d) x ≤ ‖t + s • d‖ + b - ‖t‖ + s * h}

/-- Every test set can be completed before choosing the common pose. -/
theorem cut_universal {K : Set Plane} (hK : IsUniversalCover K)
    {t d : Plane} {b h : ℝ} (ht : ∀ x ∈ K, dot2 t x ≤ b)
    (hd : ∀ x ∈ K, dot2 d x ≤ h) : IsUniversalCover (cut K t d b h) := by
  intro S hS
  obtain ⟨M, hSM, hM⟩ := exists_orbiform_superset hS
  obtain ⟨g, hfit⟩ := hK M hM.2.1
  have hp := hM.image_isometry g
  have ht' : supportFn (g '' M) t ≤ b :=
    (hp.supportFn_le_iff t b).mpr fun x hx => ht x (hfit hx)
  have hd' : supportFn (g '' M) d ≤ h :=
    (hp.supportFn_le_iff d h).mpr fun x hx => hd x (hfit hx)
  refine ⟨g, ?_⟩
  intro x hx
  have hx' : x ∈ g '' M := Set.image_mono hSM hx
  refine ⟨hfit hx', ?_⟩
  intro s hs
  exact (hp.dot2_le_supportFn _ hx').trans (support_cut hp ht' hd' hs)

/-- An entire cone of cuts preserves both convexity and universality. -/
theorem cut_convex_universal {K : Set Plane} (hK : IsConvexUniversalCover K)
    {t d : Plane} {b h : ℝ} (ht : ∀ x ∈ K, dot2 t x ≤ b)
    (hd : ∀ x ∈ K, dot2 d x ≤ h) : IsConvexUniversalCover (cut K t d b h) := by
  refine ⟨?_, cut_universal hK.2 ht hd⟩
  intro x hx y hy a c ha hc hac
  refine ⟨hK.1 hx.1 hy.1 ha hc hac, ?_⟩
  intro s hs
  rw [dot2_add_right, dot2_smul_right, dot2_smul_right]
  exact (add_le_add (mul_le_mul_of_nonneg_left (hx.2 s hs) ha)
    (mul_le_mul_of_nonneg_left (hy.2 s hs) hc)).trans_eq
    (by rw [← add_mul, hac, one_mul])

end C13b.Contact82
