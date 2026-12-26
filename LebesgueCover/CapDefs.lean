module

public import LebesgueCover.Geom

@[expose] public section

open Real Complex

namespace C13b.ZG

/-- A lower-chord crossing together with the cut and support conditions of the
double-lower alternative. -/
def LowerExit (O : Set Plane) : Prop :=
  (∃ x ∈ O, ∃ u ∈ Set.Icc (0 : ℝ) 1, x = Ue_R + u • (Te_R - Ue_R)) ∧
  1 / 2 ≤ supportFn O Aminus_R ∧
  supportFn O p_R ≤ 1 / 2 ∧ supportFn O (-q_R) ≤ 1 / 2

/-- Both the body and its reflection in the (w)-axis satisfy the lower exit conditions. -/
def DoubleLower (O : Set Plane) : Prop :=
  LowerExit O ∧ LowerExit (reflIso (2 * Real.pi / 3) '' O)

lemma lower_refl_invol (z : Plane) :
    reflIso (2 * Real.pi / 3) (reflIso (2 * Real.pi / 3) z) = z :=
  (reflIso (2 * Real.pi / 3)).left_inv z

lemma lower_refl_image_image (O : Set Plane) :
    reflIso (2 * Real.pi / 3) '' (reflIso (2 * Real.pi / 3) '' O) = O := by
  ext z
  constructor
  · rintro ⟨y, ⟨x, hx, rfl⟩, rfl⟩
    rwa [lower_refl_invol]
  · intro hz
    exact ⟨_, ⟨z, hz, rfl⟩, lower_refl_invol z⟩

lemma DoubleLower.reflect {O : Set Plane} (h : DoubleLower O) :
    DoubleLower (reflIso (2 * Real.pi / 3) '' O) := by
  refine ⟨h.2, ?_⟩
  rw [lower_refl_image_image]
  exact h.1

noncomputable def capζ : ℝ :=
  dot2 e0_R Te_R - 1 / 2

noncomputable def capρ : ℝ :=
  2 * ε_R / (ε_R + capζ)

noncomputable def capΔ : Plane :=
  capρ • (Te_R - Ue_R)

noncomputable def capZ (s : ℝ) : Plane :=
  Ue_R + s • capΔ

noncomputable def capκ : ℝ :=
  dot2 (Jvec e0_R) capΔ ^ 2 / (4 * ε_R)

noncomputable def capBc : ℝ :=
  (1 + capκ) / (1 + 2 * capκ)

noncomputable def capdc : ℝ :=
  (1 - 2 * capκ) / (1 + 2 * capκ)

noncomputable def capUp (d : ℝ) : Plane :=
  ⟨1 / 2, d⟩

noncomputable def capFRoot (z : Plane) : ℝ :=
  Real.sqrt (1 - (1 / 2 - z.re) ^ 2)

noncomputable def capF (z : Plane) : ℝ :=
  z.im + capFRoot z

noncomputable def capSlope (z : Plane) : ℝ :=
  capΔ.im + (1 / 2 - z.re) * capΔ.re / capFRoot z

noncomputable def capD1 : ℝ :=
  capF (capZ capBc)

noncomputable def capGap : ℝ :=
  1 / 2 - dot2 Aminus_R (N_R capD1)

noncomputable def capQRoot : ℝ :=
  Real.sqrt (1 - capGap ^ 2)

noncomputable def capQm : ℝ :=
  dot2 (Jvec Aminus_R) (N_R capD1) - capQRoot

noncomputable def capC : ℝ :=
  capGap * dot2 Aminus_R j_R / capQRoot - dot2 (Jvec Aminus_R) j_R

noncomputable def capY : Plane :=
  (1 / 2 : ℝ) • Aminus_R + capQm • Jvec Aminus_R

noncomputable def capP : Plane :=
  meetR Ue_R (N_R capD1)

noncomputable def capP1 : Plane :=
  capP - Ue_R

noncomputable def capP2 : Plane :=
  capP - N_R capD1

noncomputable def capDet : ℝ :=
  cross2 capP1 capP2

noncomputable def capB (h : ℝ) : Plane :=
  rotIso h (-e0_R)

noncomputable def capA (h : ℝ) : Plane :=
  rotIso h (⟨0, 1⟩ : Plane)

noncomputable def capFdir (h : ℝ) : Plane :=
  rotIso h f_R

noncomputable def capLam (h : ℝ) : ℝ :=
  cross2 (capB h) capP2 / capDet

noncomputable def capMu (h : ℝ) : ℝ :=
  cross2 capP1 (capB h) / capDet

noncomputable def capCA : ℝ :=
  capC * dot2 (capA γ_R) (Jvec Aminus_R) + capMu γ_R * dot2 capP2 j_R

noncomputable def capL0 : ℝ :=
  -dot2 (capB γ_R) capP - dot2 (capFdir γ_R) Z_R + dot2 (capA γ_R) capY - 1 / 2

noncomputable def capM0 : ℝ :=
  -capLam γ_R * dot2 capP1 capΔ - (capFdir γ_R).im * capSlope Ue_R +
    capCA * capSlope (capZ capBc) * capdc

end C13b.ZG

