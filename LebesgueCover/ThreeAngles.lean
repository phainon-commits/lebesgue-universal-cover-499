/- Adapted from G. Du's C_13b upper-bound formalization (Apache-2.0).
   Modified for the three-orientation rational 499-gon. See NOTICE. -/
module

public import LebesgueCover.Classification
public import LebesgueCover.CapTurn
public import LebesgueCover.FrameLower

@[expose] public section

open Set Real Complex

namespace C13b.ZG

set_option maxHeartbeats 1300000
set_option maxRecDepth 6000


private lemma fail_image {K M : Set Plane} (hf : ¬ Covers K M)
    (g : Plane ≃ᵢ Plane) : ¬ Covers K (g '' M) := by
  rintro ⟨g',h⟩
  exact hf ⟨g.trans g',by rintro _ ⟨x,hx,rfl⟩; exact h ⟨g x,⟨x,hx,rfl⟩,rfl⟩⟩

private lemma fail_frame {K M : Set Plane} (hf : ¬ Covers K M)
    (θ : ℝ) (q : Plane) : ¬ Covers K (centeredFrame M θ q) :=
  fail_image (fail_image hf (rotIso (-θ))) (transIso q)

lemma small_contacts_cover {M : Set Plane} (hM : IsOrbiform M) (hsub : M ⊆ regHex)
    {d b c : ℝ} (hC : HexContacts M d b c) (hd : |d| < 0.115) (hb : |b| < 0.115) :
    Covers (exactPolySet planes499) M := by
  by_contra hf
  obtain ⟨k,hev⟩ := classify_failure hM hsub hf
  have hrot := hM.image_isometry (rotIso (k * (Real.pi/3)))
  have hhex := rot_frame_regHex hsub k
  rcases hev with hu | hl
  · obtain ⟨d',b',c',hC',hd',hc'⟩ := hu.1
    have ha : (0.115 : ℝ) < a_R := by norm_num [a_R]
    rcases (hC.rot_small_pair hM hsub hd hb hC').2.1 with hu'|hu'
    · linarith only [hd',ha,(abs_lt.mp hu').2]
    · linarith only [hc',ha,(abs_lt.mp hu').2]
  · obtain ⟨d',b',c',hC'⟩ := HexContacts.exist hrot hhex
    obtain ⟨hd',hb'⟩ := hl.contact_bounds hrot hhex hC'
    rcases (hC.rot_small_pair hM hsub hd hb hC').1 with hl'|hl'
    · linarith only [hd',(abs_lt.mp hl').1]
    · linarith only [hb',(abs_lt.mp hl').1]

/-- The one surviving reflection at the second angle supplies a third angle. -/
lemma reflected_lower_cover {M : Set Plane} (hM : IsOrbiform M) (hsub : M ⊆ regHex)
    (hL : DoubleLower M) {h : ℝ} {q : Plane} (hh : 0 ≤ h) (hg : h < γ_R)
    (hsub' : centeredFrame M (Real.pi / 6 + h) q ⊆ regHex)
    (hL' : DoubleLower (reflIso 0 '' centeredFrame M (Real.pi / 6 + h) q)) :
    Covers (exactPolySet planes499) M := by
  let T := centeredFrame M (Real.pi / 6 + h) q
  have hT : IsOrbiform T := centeredFrame_orbiform hM _ _
  have hT' := hT.image_isometry (reflIso 0)
  have hsT' : reflIso 0 '' T ⊆ regHex := by
    rintro _ ⟨x,hx,rfl⟩
    simpa using reflIso_k_pi_div_six_regHex 0 (hsub' hx)
  obtain ⟨d,b,c,hC⟩ := HexContacts.exist hM hsub
  obtain ⟨d',b',c',hC'⟩ := HexContacts.exist hT' hsT'
  obtain ⟨hd,hb⟩ := hL.contact_bounds hM hsub hC
  obtain ⟨hd',hb'⟩ := hL'.contact_bounds hT' hsT' hC'
  have hplus := (hL.second_angle_signs hM hsub).2
  have hplus' := (hL'.second_angle_signs hT' hsT').2
  obtain ⟨t,q',hs,hdd,hbb,hcc,hct,hdt,hbt⟩ :=
    third_frame_contacts_R hM hsub hh hg hplus hplus' hsT' hC hC'
      hd hb hd' hb' hL.1.2.2.1 hL'.1.2.2.1
  by_contra hf
  exact (fail_frame hf (-t) q') (small_contacts_cover (centeredFrame_orbiform hM (-t) q') hs hct hdt hbt)

lemma second_root_cover {M : Set Plane} (hM : IsOrbiform M) (hsub : M ⊆ regHex)
    (hL : DoubleLower M) {h : ℝ} (hh : 0 ≤ h) (hg : h < γ_R)
    (hz : hexDev M (Real.pi / 6 + h) = 0) :
    Covers (exactPolySet planes499) M := by
  obtain ⟨q,hsub'⟩ := centeredFrame_exists hM hz
  have ho := (hL.second_frame_bounds hM hsub ⟨hh,hg.le⟩ hz hsub').1
  let T := centeredFrame M (Real.pi / 6 + h) q
  have hT : IsOrbiform T := centeredFrame_orbiform hM _ _
  by_contra hf
  obtain ⟨k,hev⟩ := classify_failure hT hsub' (fail_frame hf _ q)
  rcases hev with hu|hl
  · obtain ⟨z,hz',hseg⟩ := hu.2.1
    exact second_frame_upper_impossible_R hsub hh hg.le ho hseg hz'
  have hrot := hT.image_isometry (rotIso (k * (Real.pi/3)))
  have hhex := rot_frame_regHex hsub' k
  obtain ⟨d,b,c,hC⟩ := HexContacts.exist hT hsub'
  obtain ⟨d',b',c',hC'⟩ := HexContacts.exist hrot hhex
  obtain ⟨hd',hb'⟩ := hl.contact_bounds hrot hhex hC'
  obtain ⟨hd,hb,hc⟩ := second_contacts_lower_R hM hsub hL hh hg.le hsub' ho hC
  have hk := hC.rot_candidates hT hsub' (D := -0.12039)
    (by linarith only [hd]) (by linarith only [hb]) (by linarith only [hc]) hC' hd' hb'
  rw [rot_frame_mod_six T k] at hl
  rcases hk with h3|h4
  · rw [h3, show (((3 : ℤ) : ℝ) * (Real.pi/3)) = Real.pi by push_cast; ring] at hl
    exact hL.second_frame_halfturn_not_lower hM hsub ⟨hh,hg.le⟩ hz hsub' hl
  · rw [h4, show (((4 : ℤ) : ℝ) * (Real.pi/3)) = 4 * (Real.pi/3) by push_cast; ring] at hl
    have hH := hl.reflect
    rw [rot_four_lower_reflect] at hH
    exact hf (reflected_lower_cover hM hsub hL hh hg hsub' hH)

theorem place_balanced {M : Set Plane} (hM : IsOrbiform M) (hsub : M ⊆ regHex)
    (hbal : hexDev M (-δ_R) * hexDev M δ_R ≤ 0) :
    Covers (exactPolySet planes499) M := by
  by_contra hf
  obtain ⟨k,hev⟩ := classify_failure hM hsub hf
  let g := rotIso (k * (Real.pi / 3))
  have hO := hM.image_isometry g
  have hhex := rot_frame_regHex hsub k
  rcases hev with hu|hl
  · have hbal' : hexDev (g '' M) (-δ_R) * hexDev (g '' M) δ_R ≤ 0 := by
      rw [IsOrbiform.hexDev_rot_k hM k δ_R]
      exact hbal
    exact initial_no_upper hO hhex hbal' hu
  obtain ⟨f,hM',hs',hl',h,hh,hg,hz⟩ := hl.exists_second_angle hO hhex
  exact fail_image (fail_image hf g) f (second_root_cover hM' hs' hl' hh hg hz)

theorem universal_cover_499 : IsConvexUniversalCover (exactPolySet planes499) := by
  refine ⟨convex_exactPolySet planes499, fun S hS => ?_⟩
  obtain ⟨M, hSM, hM⟩ := exists_orbiform_superset hS
  obtain ⟨g, hsub, hbal⟩ := IsOrbiform.exists_balanced_in_regHex hM δ_R_pos δ_R_lt
  obtain ⟨g', hg'⟩ := place_balanced (hM.image_isometry g) hsub hbal
  exact ⟨g.trans g', fun z ⟨x, hx, hxz⟩ => hg' ⟨g x, ⟨x, hSM hx, rfl⟩, hxz⟩⟩

end C13b.ZG
