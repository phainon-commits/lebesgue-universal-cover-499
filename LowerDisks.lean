import LowerTrials

/-!
# An intersection of unit disks from a cyclic system of unit chords

For centers on the same circle, two distinct unit-distance neighbours
at each center suffice to control the diameter of the intersection.
Choose the center maximizing the absolute projection, then exchange
the two test points if necessary. An elementary rank-two identity avoids
any parametrization of normal cones.
-/

open Set

namespace C13b.LowerDisks

open C13b.LowerPieces27

def disks (s : Set Plane) : Set Plane := {x | ∀ z ∈ s, dist x z ≤ 1}

theorem identify {s : Set Plane} (hs : HasUnitDiameter s)
    (hd : HasUnitDiameter (disks s)) : unitHull s = disks s := by
  ext x
  constructor
  · intro hx p hp
    exact hx p (hs p hp)
  · intro hx p hp
    exact hd x hx p hp

/-- The 3 by 3 matrix of pairings between two triples in the plane
    has determinant zero. -/
theorem rank_two (a b t p q u : Plane) :
    (dot2 a p * dot2 b q - dot2 a q * dot2 b p) * dot2 t u =
    (dot2 a u * dot2 b q - dot2 a q * dot2 b u) * dot2 t p +
    (dot2 a p * dot2 b u - dot2 a u * dot2 b p) * dot2 t q := by
  simp only [dot2_apply]
  ring

theorem transfer {a b p q t u : Plane}
    (ha : 0 < dot2 a p) (hb : 0 < dot2 b q)
    (haq : dot2 a q = 0) (hbp : dot2 b p = 0)
    (hau : 0 ≤ dot2 a u) (hbu : 0 ≤ dot2 b u)
    (htp : 0 ≤ dot2 t p) (htq : 0 ≤ dot2 t q) :
    0 ≤ dot2 t u := by
  have h := rank_two a b t p q u
  simp only [haq, hbp, zero_mul, mul_zero, sub_zero] at h
  apply nonneg_of_mul_nonneg_right _ (mul_pos ha hb)
  rw [h]
  exact add_nonneg (mul_nonneg (mul_nonneg hau hb.le) htp)
    (mul_nonneg (mul_nonneg ha.le hbu) htq)

theorem perpendicular {c p : Plane} (hp : ‖p‖ = ‖c‖) :
    dot2 (-(c + p)) (p - c) = 0 := by
  simp only [dot2_neg_left, dot2_add_left, dot2_sub_right, dot2_self]
  rw [hp, dot2_comm c p]
  ring

theorem transverse {c p q : Plane} (hp : ‖p‖ = ‖c‖) (hq : ‖q‖ = ‖c‖)
    (hpc : ‖p - c‖ = 1) (hqc : ‖q - c‖ = 1) (hne : p ≠ q) :
    0 < dot2 (-(c + q)) (p - c) := by
  have diff : 0 < ‖q - p‖ ^ 2 := pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne.symm)) 2
  rw [norm_sub_sq_dot2, hp, hq] at diff
  have sp := norm_sub_sq_dot2 p c
  have sq := norm_sub_sq_dot2 q c
  rw [hpc, hp] at sp
  rw [hqc, hq] at sq
  simp only [dot2_neg_left, dot2_add_left, dot2_sub_right, dot2_self]
  rw [dot2_comm c p]
  linarith only [diff, sp, sq]

theorem edge_nonneg {p c y : Plane} (h : dist y p ≤ 1) (he : ‖p - c‖ = 1) :
    0 ≤ dot2 (y - c) (p - c) := by
  have hs : ‖(y - c) - (p - c)‖ ^ 2 ≤ (1 : ℝ) ^ 2 := by
    rw [sub_sub_sub_cancel_right, ← dist_eq_norm]
    exact pow_le_pow_left₀ dist_nonneg h 2
  rw [norm_sub_sq_dot2, he] at hs
  linarith only [hs, sq_nonneg ‖y - c‖]

theorem one_side {c p q x y : Plane} (hp : ‖p‖ = ‖c‖) (hq : ‖q‖ = ‖c‖)
    (hpc : ‖p - c‖ = 1) (hqc : ‖q - c‖ = 1) (hne : p ≠ q)
    (hx : dist x c ≤ 1) (hyp : dist y p ≤ 1) (hyq : dist y q ≤ 1)
    (hu : dot2 p (x - y) ≤ -dot2 c (x - y))
    (hv : dot2 q (x - y) ≤ -dot2 c (x - y)) : dist x y ≤ 1 := by
  have hau : 0 ≤ dot2 (-(c + q)) (x - y) := by
    rw [dot2_neg_left, dot2_add_left]
    linarith only [hv]
  have hbu : 0 ≤ dot2 (-(c + p)) (x - y) := by
    rw [dot2_neg_left, dot2_add_left]
    linarith only [hu]
  have ht := transfer (transverse hp hq hpc hqc hne) (transverse hq hp hqc hpc hne.symm)
    (perpendicular hq) (perpendicular hp) hau hbu (edge_nonneg hyp hpc) (edge_nonneg hyq hqc)
  have hs : ‖(y - c) + (x - y)‖ ^ 2 ≤ (1 : ℝ) ^ 2 := by
    rw [add_comm, sub_add_sub_cancel, ← dist_eq_norm]
    exact pow_le_pow_left₀ dist_nonneg hx 2
  rw [norm_add_sq_dot2] at hs
  rw [dist_eq_norm]
  linarith only [ht, hs, sq_nonneg ‖y - c‖, sq_nonneg (‖x - y‖ - 1)]

/-- The centers and the intersection need not have any declared ordering. -/
theorem disks_diameter {ι : Type} [Fintype ι] [Nonempty ι] (v : ι → Plane)
    (contacts : ∀ i : ι, ∃ p ∈ Set.range v, ∃ q ∈ Set.range v,
      ‖p‖ = ‖v i‖ ∧ ‖q‖ = ‖v i‖ ∧ ‖p - v i‖ = 1 ∧ ‖q - v i‖ = 1 ∧ p ≠ q) :
    HasUnitDiameter (disks (Set.range v)) := by
  intro x hx y hy
  obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ
    (fun i => |dot2 (v i) (x - y)|) Finset.univ_nonempty
  have hit : v i ∈ Set.range v := ⟨i, rfl⟩
  have best : ∀ w ∈ Set.range v, |dot2 w (x - y)| ≤ |dot2 (v i) (x - y)| := by
    rintro _ ⟨j, rfl⟩
    exact hi j (Finset.mem_univ j)
  obtain ⟨p, hp, q, hq, ep, eq, dp, dq, ne⟩ := contacts i
  rcases le_total (dot2 (v i) (x - y)) 0 with h | h
  · have below (w : Plane) (hw : w ∈ Set.range v) :
        dot2 w (x - y) ≤ -dot2 (v i) (x - y) := by
      rw [← abs_of_nonpos h]
      exact (le_abs_self _).trans (best w hw)
    exact one_side ep eq dp dq ne (hx _ hit) (hy _ hp) (hy _ hq) (below p hp) (below q hq)
  · have below (w : Plane) (hw : w ∈ Set.range v) :
        dot2 w (y - x) ≤ -dot2 (v i) (y - x) := by
      have hw' := best w hw
      rw [abs_of_nonneg h] at hw'
      rw [← neg_sub x y, dot2_neg_right, dot2_neg_right, neg_neg]
      exact (neg_le_abs _).trans hw'
    rw [dist_comm]
    exact one_side ep eq dp dq ne (hy _ hit) (hx _ hp) (hx _ hq) (below p hp) (below q hq)

end C13b.LowerDisks

#print axioms C13b.LowerDisks.identify
#print axioms C13b.LowerDisks.rank_two
#print axioms C13b.LowerDisks.transfer
#print axioms C13b.LowerDisks.perpendicular
#print axioms C13b.LowerDisks.transverse
#print axioms C13b.LowerDisks.edge_nonneg
#print axioms C13b.LowerDisks.one_side
#print axioms C13b.LowerDisks.disks_diameter
