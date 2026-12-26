module

public import LebesgueCover.Frame

@[expose] public section

open Set Real Complex

namespace C13b.ZG

/-- The six face contacts in an inscribed constant-width body. -/
structure HexContacts (M : Set Plane) (d b c : ℝ) : Prop where
  negU : M_R d ∈ M
  negV : N_R b ∈ M
  negW : L_R c ∈ M
  posU : M_R d + u_R ∈ M
  posV : N_R b + v_R ∈ M
  posW : L_R c + w_R ∈ M

lemma HexContacts.exist {M : Set Plane} (hM : IsOrbiform M) (hsub : M ⊆ regHex) :
    ∃ d b c : ℝ, HexContacts M d b c := by
  obtain ⟨b, c, d, hb, hc, hd, hdu, hbv, hcw⟩ := exists_support_params hM hsub
  exact ⟨d, b, c, hd, hb, hc, hdu, hbv, hcw⟩

lemma r3h_sq : r3h ^ 2 = 3 / 4 := by
  unfold r3h
  rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  norm_num

lemma r3h_pos : 0 < r3h := by unfold r3h; positivity

lemma dot2_M_R_u (d : ℝ) : dot2 u_R (M_R d) = -(1 / 2 : ℝ) := by
  norm_num [dot2, u_R, M_R]

lemma dot2_N_R_v (b : ℝ) : dot2 v_R (N_R b) = -(1 / 2 : ℝ) := by
  rw [N_R, dot2_add_right, dot2_smul_right, dot2_smul_right, dot2_self, norm_v_R,
    dot2_v_j]
  norm_num

lemma dot2_L_R_w (c : ℝ) : dot2 w_R (L_R c) = -(1 / 2 : ℝ) := by
  rw [L_R, dot2_add_right, dot2_smul_right, dot2_smul_right, dot2_self, norm_w_R,
    dot2_w_k]
  norm_num

lemma dot2_Ju_M_R (d : ℝ) : dot2 (Jvec u_R) (M_R d) = d := by
  norm_num [dot2, u_R, Jvec, M_R]

lemma dot2_Jv_N_R (b : ℝ) : dot2 (Jvec v_R) (N_R b) = b := by
  rw [N_R, j_R, dot2_add_right, dot2_smul_right, dot2_smul_right, dot2_Jvec_self,
    dot2_Jvec_Jvec, dot2_self, norm_v_R]
  norm_num [j_R]

lemma dot2_k_L_R (c : ℝ) : dot2 k_R (L_R c) = c := by
  rw [L_R, dot2_add_right, dot2_smul_right, dot2_smul_right, dot2_self, norm_k_R,
    dot2_comm k_R w_R, dot2_w_k]
  norm_num

lemma HexContacts.of_negative {M : Set Plane} (hM : IsOrbiform M) (hsub : M ⊆ regHex)
    {d b c : ℝ} (hd : M_R d ∈ M) (hb : N_R b ∈ M) (hc : L_R c ∈ M) :
    HexContacts M d b c := by
  have hu' : ‖-u_R‖ = 1 := by rw [norm_neg, norm_u_R]
  have hv' : ‖-v_R‖ = 1 := by rw [norm_neg, norm_v_R]
  have hw' : ‖-w_R‖ = 1 := by rw [norm_neg, norm_w_R]
  refine ⟨hd, hb, hc, ?_, ?_, ?_⟩
  · rw [← sub_neg_eq_add]
    apply hM.sub_unit_mem_of_support hu' hd
    intro x hx
    rw [dot2_neg_left u_R (M_R d), dot2_M_R_u, neg_neg]
    simpa only [← neg_u_R_eq_unitVec] using (hsub hx).2.2.2.1
  · rw [← sub_neg_eq_add]
    apply hM.sub_unit_mem_of_support hv' hb
    intro x hx
    rw [dot2_neg_left v_R (N_R b), dot2_N_R_v, neg_neg]
    simpa only [← neg_v_R_eq_unitVec] using (hsub hx).2.2.2.2.1
  · rw [← sub_neg_eq_add]
    apply hM.sub_unit_mem_of_support hw' hc
    intro x hx
    rw [dot2_neg_left w_R (L_R c), dot2_L_R_w, neg_neg]
    simpa only [← neg_w_R_eq_unitVec] using (hsub hx).2.2.2.2.2

lemma HexContacts.support_u {M : Set Plane} (hM : IsOrbiform M) (hsub : M ⊆ regHex)
    {d b c : ℝ} (h : HexContacts M d b c) :
    IsAngleSupport M 0 (M_R d + u_R) := by
  refine ⟨h.posU, ?_⟩
  rw [hAng_regHex_zero hM hsub, ← u_R_eq_unitVec, dot2_add_right, dot2_M_R_u, dot2_self,
    norm_u_R]
  norm_num

lemma HexContacts.support_v {M : Set Plane} (hM : IsOrbiform M) (hsub : M ⊆ regHex)
    {d b c : ℝ} (h : HexContacts M d b c) :
    IsAngleSupport M (Real.pi / 3) (N_R b + v_R) := by
  refine ⟨h.posV, ?_⟩
  rw [hAng_regHex_sixty hM hsub, ← v_R_eq_unitVec, dot2_add_right, dot2_N_R_v, dot2_self,
    norm_v_R]
  norm_num

lemma HexContacts.support_w {M : Set Plane} (hM : IsOrbiform M) (hsub : M ⊆ regHex)
    {d b c : ℝ} (h : HexContacts M d b c) :
    IsAngleSupport M (2 * Real.pi / 3) (L_R c + w_R) := by
  refine ⟨h.posW, ?_⟩
  rw [hAng_regHex_onetwenty hM hsub, ← w_R_eq_unitVec, dot2_add_right, dot2_L_R_w, dot2_self,
    norm_w_R]
  norm_num

lemma HexContacts.unique {M : Set Plane} (hM : IsOrbiform M) (hsub : M ⊆ regHex)
    {d b c e f g : ℝ} (h : HexContacts M d b c) (h' : HexContacts M e f g) :
    d = e ∧ b = f ∧ c = g := by
  have hU := (h.support_u hM hsub).unique hM (h'.support_u hM hsub)
  have hV := (h.support_v hM hsub).unique hM (h'.support_v hM hsub)
  have hW := (h.support_w hM hsub).unique hM (h'.support_w hM hsub)
  have hdu := congrArg (dot2 (Jvec u_R)) (add_right_cancel hU)
  have hdv := congrArg (dot2 (Jvec v_R)) (add_right_cancel hV)
  have hdw := congrArg (dot2 k_R) (add_right_cancel hW)
  simpa only [dot2_Ju_M_R, dot2_Jv_N_R, dot2_k_L_R] using And.intro hdu (And.intro hdv hdw)

lemma rot60_M_R (d : ℝ) : rotIso (Real.pi / 3) (M_R d) = N_R d := by
  apply Complex.ext <;>
    simp [rotIso_apply, ← v_R_eq_unitVec, v_R, M_R, N_R, j_R] <;> ring

lemma rot60_N_R (b : ℝ) : rotIso (Real.pi / 3) (N_R b) = L_R (-b) := by
  have hs := r3h_sq
  apply Complex.ext <;>
    simp [rotIso_apply, ← v_R_eq_unitVec, v_R, w_R, N_R, L_R, j_R, k_R] <;>
    nlinarith only [hs, congrArg (fun t : ℝ => b * t) hs]

lemma rot60_L_R_pos (c : ℝ) : rotIso (Real.pi / 3) (L_R c + w_R) = M_R c := by
  have hs := r3h_sq
  apply Complex.ext <;>
    simp [rotIso_apply, ← v_R_eq_unitVec, v_R, w_R, M_R, L_R, k_R] <;>
    nlinarith only [hs, congrArg (fun t : ℝ => c * t) hs]

lemma HexContacts.rotate {M : Set Plane} (hM : IsOrbiform M) (hsub : M ⊆ regHex)
    {d b c : ℝ} (h : HexContacts M d b c) :
    HexContacts (rotIso (Real.pi / 3) '' M) c d (-b) := by
  refine HexContacts.of_negative (hM.image_isometry _) ?_ ?_ ?_ ?_
  · rintro _ ⟨x, hx, rfl⟩
    simpa using rotIso_k_pi_div_three_regHex (1 : ℤ) (hsub hx)
  · exact ⟨_, h.posW, rot60_L_R_pos c⟩
  · exact ⟨_, h.negU, rot60_M_R d⟩
  · exact ⟨_, h.negV, rot60_N_R b⟩

lemma rot_frame_regHex {M : Set Plane} (hsub : M ⊆ regHex) (k : ℤ) :
    rotIso (k * (Real.pi / 3)) '' M ⊆ regHex := by
  rintro _ ⟨x, hx, rfl⟩
  exact rotIso_k_pi_div_three_regHex k (hsub hx)

lemma rot_frame_mod_six (M : Set Plane) (k : ℤ) :
    rotIso (k * (Real.pi / 3)) '' M = rotIso ((k % 6 : ℤ) * (Real.pi / 3)) '' M := by
  apply congrArg (fun f : Plane → Plane => f '' M)
  funext x
  have hk : (k : ℝ) = ((k % 6 : ℤ) : ℝ) + 6 * ((k / 6 : ℤ) : ℝ) := by
    exact_mod_cast (Int.emod_add_mul_ediv k 6).symm
  rw [show (k : ℝ) * (Real.pi / 3) =
    ((k % 6 : ℤ) : ℝ) * (Real.pi / 3) + (k / 6 : ℤ) * (2 * Real.pi) by rw [hk]; ring,
    rotIso_period_int]

lemma rot_frame_step (M : Set Plane) (k : ℤ) :
    rotIso (Real.pi / 3) '' (rotIso (k * (Real.pi / 3)) '' M) =
      rotIso ((k + 1 : ℤ) * (Real.pi / 3)) '' M := by
  rw [Set.image_image]
  congr 1
  funext x
  rw [rotIso_add_angle]
  congr 2
  push_cast
  ring

/-- The signed permutations of the three contact coordinates under the six rotations. -/
lemma HexContacts.rot_table {M : Set Plane} (hM : IsOrbiform M) (hsub : M ⊆ regHex)
    {d b c : ℝ} (h : HexContacts M d b c) (k : ℤ) :
    let O := rotIso (k * (Real.pi / 3)) '' M
    (k % 6 = 0 ∧ HexContacts O d b c) ∨
    (k % 6 = 1 ∧ HexContacts O c d (-b)) ∨
    (k % 6 = 2 ∧ HexContacts O (-b) c (-d)) ∨
    (k % 6 = 3 ∧ HexContacts O (-d) (-b) (-c)) ∨
    (k % 6 = 4 ∧ HexContacts O (-c) (-d) b) ∨
    (k % 6 = 5 ∧ HexContacts O b (-c) d) := by
  have h1 : HexContacts (rotIso ((1 : ℤ) * (Real.pi / 3)) '' M) c d (-b) := by
    simpa using h.rotate hM hsub
  have hstep (i : ℤ) {x y z : ℝ}
      (hi : HexContacts (rotIso (i * (Real.pi / 3)) '' M) x y z) :
      HexContacts (rotIso ((i + 1 : ℤ) * (Real.pi / 3)) '' M) z x (-y) := by
    rw [← rot_frame_step]
    exact hi.rotate (hM.image_isometry _) (rot_frame_regHex hsub i)
  have h2 := hstep 1 h1
  have h3 := hstep 2 (by norm_num at h2 ⊢; exact h2)
  have h4 := hstep 3 (by norm_num at h3 ⊢; exact h3)
  have h5 := hstep 4 (by norm_num at h4 ⊢; exact h4)
  have hc : k % 6 = 0 ∨ k % 6 = 1 ∨ k % 6 = 2 ∨ k % 6 = 3 ∨ k % 6 = 4 ∨ k % 6 = 5 := by
    have ho := Int.emod_nonneg k (by norm_num : (6 : ℤ) ≠ 0)
    have ht := Int.emod_lt_of_pos k (by norm_num : (0 : ℤ) < 6)
    omega
  dsimp only
  rw [rot_frame_mod_six M k]
  rcases hc with h0 | h0 | h0 | h0 | h0 | h0 <;> rw [h0]
  · left
    refine ⟨rfl, ?_⟩
    have he : rotIso 0 '' M = M := by ext x; simp only [Set.mem_image, rotIso_angle_zero, exists_eq_right]
    simpa only [Int.cast_zero, zero_mul, he] using h
  · exact Or.inr (Or.inl ⟨rfl, h1⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨rfl, by norm_num at h2 ⊢; exact h2⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, by norm_num at h3 ⊢; exact h3⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, by norm_num at h4 ⊢; exact h4⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, by norm_num at h5 ⊢; exact h5⟩))))

lemma HexContacts.rot_candidates {M : Set Plane} (hM : IsOrbiform M) (hsub : M ⊆ regHex)
    {d b c D : ℝ} (h : HexContacts M d b c) (hd : D < d) (hb : D < b) (hc : D < c)
    {k : ℤ} {d' b' c' : ℝ}
    (h' : HexContacts (rotIso (k * (Real.pi / 3)) '' M) d' b' c')
    (hd' : d' ≤ D) (hb' : b' ≤ D) : k % 6 = 3 ∨ k % 6 = 4 := by
  have huniq {e f g : ℝ} (h₀ : HexContacts (rotIso (k * (Real.pi / 3)) '' M) e f g) :=
    h'.unique (hM.image_isometry _) (rot_frame_regHex hsub k) h₀
  rcases h.rot_table hM hsub k with h0 | h1 | h2 | h3 | h4 | h5
  · have := (huniq h0.2).1
    linarith
  · have := (huniq h1.2).1
    linarith
  · have := (huniq h2.2).2.1
    linarith
  · exact Or.inl h3.1
  · exact Or.inr h4.1
  · have := (huniq h5.2).1
    linarith

/-- Each pair of coordinates in a rotated frame contains one of the two small absolute contacts. -/
lemma HexContacts.rot_small_pair {M : Set Plane} (hM : IsOrbiform M) (hsub : M ⊆ regHex)
    {d b c ε : ℝ} (h : HexContacts M d b c) (hd : |d| < ε) (hb : |b| < ε)
    {k : ℤ} {d' b' c' : ℝ}
    (h' : HexContacts (rotIso (k * (Real.pi / 3)) '' M) d' b' c') :
    (|d'| < ε ∨ |b'| < ε) ∧ (|d'| < ε ∨ |c'| < ε) ∧ (|b'| < ε ∨ |c'| < ε) := by
  have huniq {e f g : ℝ} (h₀ : HexContacts (rotIso (k * (Real.pi / 3)) '' M) e f g) :=
    h'.unique (hM.image_isometry _) (rot_frame_regHex hsub k) h₀
  rcases h.rot_table hM hsub k with h0 | h1 | h2 | h3 | h4 | h5
  · obtain ⟨rfl, rfl, rfl⟩ := huniq h0.2
    exact ⟨Or.inl hd, Or.inl hd, Or.inl hb⟩
  · obtain ⟨rfl, rfl, rfl⟩ := huniq h1.2
    exact ⟨Or.inr hd, Or.inr (by rwa [abs_neg]), Or.inl hd⟩
  · obtain ⟨rfl, rfl, rfl⟩ := huniq h2.2
    exact ⟨Or.inl (by rwa [abs_neg]), Or.inl (by rwa [abs_neg]), Or.inr (by rwa [abs_neg])⟩
  · obtain ⟨rfl, rfl, rfl⟩ := huniq h3.2
    exact ⟨Or.inl (by rwa [abs_neg]), Or.inl (by rwa [abs_neg]), Or.inl (by rwa [abs_neg])⟩
  · obtain ⟨rfl, rfl, rfl⟩ := huniq h4.2
    exact ⟨Or.inr (by rwa [abs_neg]), Or.inr hb, Or.inr hb⟩
  · obtain ⟨rfl, rfl, rfl⟩ := huniq h5.2
    exact ⟨Or.inl hb, Or.inl hb, Or.inr hd⟩

end C13b.ZG
