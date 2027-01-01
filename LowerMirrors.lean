import LowerEvidence
import LowerRegular
import Mathlib.Tactic.FinCases

/-!
# Exact mirror symmetry for the concrete 24 tests

The two omitted reflected endpoints in each irregular table are verified
to lie on the mirror. Unit ball hulls inherit the symmetry of the seeds.
-/

namespace C13b.LowerMirrors

open C13b.LowerPieces27 C13b.LowerGrid C13b.LowerTrials C13b.LowerEvidence
open C13b.LowerRegular

def Mirror (s : Set Plane) (a : ℝ) : Prop := ∀ z ∈ s, reflIso a z ∈ s

theorem maps_hull (g : Plane ≃ᵢ Plane) {s : Set Plane} (hs : ∀ x ∈ s, g x ∈ s) :
    ∀ z ∈ unitHull s, g z ∈ unitHull s := by
  intro z hz p hp
  have pre : ∀ x ∈ s, dist (g.symm p) x ≤ 1 := by
    intro x hx
    rw [← g.dist_eq (g.symm p) x, g.apply_symm_apply]
    exact hp (g x) (hs x hx)
  rw [← g.apply_symm_apply p, g.dist_eq]
  exact hz _ pre

theorem disk_mirror : Mirror disk 0 := by
  intro x hx
  change ‖x‖ ≤ 1 / 2 at hx
  change ‖reflIso 0 x‖ ≤ 1 / 2
  simpa [reflIso_apply, norm_mul, norm_unitVec] using hx

theorem regular_mirror (k : ℕ) : Mirror (regular k) 0 := by
  unfold Mirror regular
  apply maps_hull
  rintro _ ⟨i, rfl⟩
  let j := 2 * k + 3 - i.val
  have hj : j + i.val = 2 * k + 3 := by dsimp [j]; omega
  have hr : (j : ℝ) + (i.val : ℝ) = 2 * (k : ℝ) + 3 := by exact_mod_cast hj
  have ha : phase k j = 2 * Real.pi - phase k i.val := by
    have he := congrArg (fun r : ℝ => r * gap k) hr
    change ((j : ℝ) + (i.val : ℝ)) * gap k = (2 * (k : ℝ) + 3) * gap k at he
    unfold phase
    linarith only [he, gap_scale k]
  have rot : reflIso 0 (vertex k i) = position k j := by
    change reflIso 0 (position k i.val) = position k j
    apply Complex.ext <;>
      simp [position, unitVec, ha, Real.cos_two_pi_sub, Real.sin_two_pi_sub]
  rw [rot]
  exact one_wrap k j (by omega)

def startsOnAxis : List Sample → Bool
  | [] => true
  | x :: _ => x.1 == 0

def endpoints (xs : List Sample) : Bool :=
  startsOnAxis xs && startsOnAxis xs.tail.reverse

theorem keep_tail {xs : List Sample} {x : Sample} (h : startsOnAxis xs = true)
    (hx : x ∈ xs) (hne : x.1 ≠ 0) : x ∈ xs.tail := by
  cases xs with
  | nil => simp at hx
  | cons y ys =>
    rcases List.mem_cons.mp hx with rfl | ha
    · rw [startsOnAxis, beq_iff_eq] at h
      exact (hne h).elim
    · exact ha

theorem reflect_point {xs : List Sample} (he : endpoints xs = true)
    {z : Grid} (hz : z ∈ expand xs) : (-z.1, z.2) ∈ expand xs := by
  rw [endpoints, Bool.and_eq_true_iff] at he
  obtain ⟨p, hp, form⟩ := recover hz
  have first : original p ∈ expand xs :=
    List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨p, hp, rfl⟩))
  rcases form with rfl | rfl
  · change reflected p ∈ expand xs
    by_cases h : p.1 = 0
    · have eq : reflected p = original p := by simp [reflected, original, h]
      exact eq.symm ▸ first
    have h₀ := keep_tail he.1 hp h
    have h₁ := keep_tail he.2 (List.mem_reverse.mpr h₀) h
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨p, h₁, rfl⟩))
  · simpa only [reflected, original, neg_neg] using first

theorem point_image (p : Grid) :
    reflIso (Real.pi / 2) (point p) = point (-p.1, p.2) := by
  rw [reflIso_apply, show 2 * (Real.pi / 2) = Real.pi by ring]
  apply Complex.ext <;> simp [unitVec, point, neg_div]

theorem irregular_mirror {xs : List Sample} (he : endpoints xs = true) :
    Mirror (irregular (expand xs)) (Real.pi / 2) := by
  unfold Mirror irregular
  apply maps_hull
  rintro _ ⟨p, hp, rfl⟩
  exact ⟨(-p.1, p.2), reflect_point he hp, (point_image p).symm⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
theorem cloud_mirror (j : Fin 18) :
    Mirror (irregular (clouds j)) (Real.pi / 2) := by
  fin_cases j
  · exact irregular_mirror (xs := samples06) (by decide +kernel)
  · exact irregular_mirror (xs := samples07) (by decide +kernel)
  · exact irregular_mirror (xs := samples08) (by decide +kernel)
  · exact irregular_mirror (xs := samples09) (by decide +kernel)
  · exact irregular_mirror (xs := samples10) (by decide +kernel)
  · exact irregular_mirror (xs := samples11) (by decide +kernel)
  · exact irregular_mirror (xs := samples12) (by decide +kernel)
  · exact irregular_mirror (xs := samples13) (by decide +kernel)
  · exact irregular_mirror (xs := samples14) (by decide +kernel)
  · exact irregular_mirror (xs := samples15) (by decide +kernel)
  · exact irregular_mirror (xs := samples16) (by decide +kernel)
  · exact irregular_mirror (xs := samples17) (by decide +kernel)
  · exact irregular_mirror (xs := samples18) (by decide +kernel)
  · exact irregular_mirror (xs := samples19) (by decide +kernel)
  · exact irregular_mirror (xs := samples20) (by decide +kernel)
  · exact irregular_mirror (xs := samples21) (by decide +kernel)
  · exact irregular_mirror (xs := samples22) (by decide +kernel)
  · exact irregular_mirror (xs := samples23) (by decide +kernel)

theorem mirror_tests (j : Fin 24) : ∃ a : ℝ, Mirror (tests j) a := by
  unfold tests family
  split
  · exact ⟨0, disk_mirror⟩
  · split
    · exact ⟨0, regular_mirror _⟩
    · exact ⟨Real.pi / 2, cloud_mirror _⟩

end C13b.LowerMirrors

#print axioms C13b.LowerMirrors.maps_hull
#print axioms C13b.LowerMirrors.disk_mirror
#print axioms C13b.LowerMirrors.regular_mirror
#print axioms C13b.LowerMirrors.keep_tail
#print axioms C13b.LowerMirrors.reflect_point
#print axioms C13b.LowerMirrors.point_image
#print axioms C13b.LowerMirrors.irregular_mirror
#print axioms C13b.LowerMirrors.cloud_mirror
#print axioms C13b.LowerMirrors.mirror_tests
#check C13b.LowerMirrors.mirror_tests
