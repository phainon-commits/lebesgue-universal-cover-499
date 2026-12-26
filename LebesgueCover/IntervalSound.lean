/- Adapted from G. Du's C_13b upper-bound formalization (Apache-2.0).
   Modified for the three-orientation rational 499-gon. See NOTICE. -/
module

public import LebesgueCover.IntervalCore
public import LebesgueCover.Defs


@[expose] public section

open Real Complex

namespace C13b


def inIv (x : ℝ) (a : Iv) : Prop :=
  (a.1 : ℝ) / (ONE : ℝ) ≤ x ∧ x ≤ (a.2 : ℝ) / (ONE : ℝ)

def inVec2 (p : Plane) (v : Vec2Iv) : Prop :=
  inIv p.re v.1 ∧ inIv p.im v.2

lemma one_pos_R : (0 : ℝ) < (ONE : ℝ) := by unfold ONE; norm_num

lemma inIv_le {x : ℝ} {a : Iv} (h : inIv x a) : a.1 ≤ a.2 := by
  have h1 : (a.1 : ℝ) / (ONE : ℝ) ≤ (a.2 : ℝ) / (ONE : ℝ) := h.1.trans h.2
  have h2 : (a.1 : ℝ) ≤ (a.2 : ℝ) := (div_le_div_iff_of_pos_right one_pos_R).mp h1
  exact_mod_cast h2

lemma divFloorNat_le (a : Int) {d : Nat} (hd : 0 < d) :
    ((divFloorNat a d : Int) : ℝ) * (d : ℝ) ≤ (a : ℝ) := by
  have hdR : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  cases a with
  | ofNat n =>
    simp only [divFloorNat, Int.ofNat_eq_natCast, Int.cast_natCast]
    have h : n / d * d ≤ n := Nat.div_mul_le_self n d
    exact_mod_cast h
  | negSucc n =>
    simp only [divFloorNat, Int.cast_negSucc]
    have h1 : n < (n / d + 1) * d := by
      have := Nat.lt_div_mul_add (a := n) hd
      linarith [Nat.add_mul (n / d) 1 d]
    have h1R : (n : ℝ) + 1 ≤ ((n / d : ℕ) + 1 : ℝ) * (d : ℝ) := by
      have : n + 1 ≤ (n / d + 1) * d := h1
      exact_mod_cast this
    push_cast at h1R ⊢
    nlinarith only [h1R]

lemma le_divCeilNat (a : Int) {d : Nat} (hd : 0 < d) :
    (a : ℝ) ≤ ((divCeilNat a d : Int) : ℝ) * (d : ℝ) := by
  have h := divFloorNat_le (-a) hd
  unfold divCeilNat
  push_cast at h ⊢
  linarith

lemma divFloor_le (a : Int) : ((divFloor a : Int) : ℝ) * (ONE : ℝ) ≤ (a : ℝ) := by
  have h := divFloorNat_le a (d := ONE_NAT) (by decide)
  simpa [divFloor, ONE, ONE_NAT] using h

lemma le_divCeil (a : Int) : (a : ℝ) ≤ ((divCeil a : Int) : ℝ) * (ONE : ℝ) := by
  have h := le_divCeilNat a (d := ONE_NAT) (by decide)
  simpa [divCeil, divCeilNat, ONE, ONE_NAT] using h

lemma inIv_zero : inIv 0 ZERO_IV := by unfold inIv ZERO_IV ONE; norm_num
lemma inIv_one : inIv 1 ONE_IV := by unfold inIv ONE_IV ONE; norm_num
lemma inIv_half : inIv (1 / 2) HALF_IV := by unfold inIv HALF_IV ONE; norm_num

lemma inIv_rat (num : Int) {den : Nat} (hd : 0 < den) :
    inIv ((num : ℝ) / (den : ℝ)) (ivRat num den) := by
  have hdR : (0 : ℝ) < (den : ℝ) := Nat.cast_pos.mpr hd
  have hO := one_pos_R
  unfold inIv ivRat
  dsimp only
  have hlo := divFloorNat_le (num * ONE) hd
  have hhi := le_divCeilNat (num * ONE) hd
  push_cast at hlo hhi
  constructor
  · rw [div_le_div_iff₀ hO hdR]; linarith
  · rw [div_le_div_iff₀ hdR hO]; linarith

lemma inIv_add {x y : ℝ} {a b : Iv} (hx : inIv x a) (hy : inIv y b) :
    inIv (x + y) (ivAdd a b) := by
  unfold inIv ivAdd at *; push_cast; constructor <;>
  · rw [add_div]; linarith

lemma inIv_sub {x y : ℝ} {a b : Iv} (hx : inIv x a) (hy : inIv y b) :
    inIv (x - y) (ivSub a b) := by
  unfold inIv ivSub at *; push_cast; constructor <;>
  · rw [sub_div]; linarith

lemma inIv_neg {x : ℝ} {a : Iv} (hx : inIv x a) : inIv (-x) (ivNeg a) := by
  unfold inIv ivNeg at *; push_cast; constructor <;>
  · rw [neg_div]; linarith

lemma inIv_union_left {x : ℝ} {a b : Iv} (hx : inIv x a) : inIv x (ivUnion a b) := by
  unfold inIv ivUnion at *; dsimp only
  have hO := one_pos_R
  constructor
  · split_ifs with h
    · exact hx.1
    · have : (b.1 : ℝ) ≤ (a.1 : ℝ) := by exact_mod_cast (Int.le_of_lt (Int.lt_of_not_ge h))
      exact (div_le_div_iff_of_pos_right hO).mpr this |>.trans hx.1
  · split_ifs with h
    · exact hx.2
    · have : (a.2 : ℝ) ≤ (b.2 : ℝ) := by exact_mod_cast (Int.le_of_lt (Int.lt_of_not_ge h))
      exact hx.2.trans ((div_le_div_iff_of_pos_right hO).mpr this)

lemma inIv_union_right {x : ℝ} {a b : Iv} (hx : inIv x b) : inIv x (ivUnion a b) := by
  unfold inIv ivUnion at *; dsimp only
  have hO := one_pos_R
  constructor
  · split_ifs with h
    · have : (a.1 : ℝ) ≤ (b.1 : ℝ) := by exact_mod_cast h
      exact (div_le_div_iff_of_pos_right hO).mpr this |>.trans hx.1
    · exact hx.1
  · split_ifs with h
    · have : (b.2 : ℝ) ≤ (a.2 : ℝ) := by exact_mod_cast h
      exact hx.2.trans ((div_le_div_iff_of_pos_right hO).mpr this)
    · exact hx.2

lemma inIv_scaleInt {x : ℝ} {a : Iv} (hx : inIv x a) (k : Int) :
    inIv (x * (k : ℝ)) (ivScaleInt a k) := by
  unfold inIv ivScaleInt at *
  split_ifs with hk
  · have hkR : (0 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    push_cast; rw [mul_div_right_comm, mul_div_right_comm]
    exact ⟨mul_le_mul_of_nonneg_right hx.1 hkR, mul_le_mul_of_nonneg_right hx.2 hkR⟩
  · have hkR : (k : ℝ) ≤ 0 := by exact_mod_cast (Int.le_of_lt (Int.lt_of_not_ge hk))
    push_cast; rw [mul_div_right_comm, mul_div_right_comm]
    exact ⟨mul_le_mul_of_nonpos_right hx.2 hkR, mul_le_mul_of_nonpos_right hx.1 hkR⟩

lemma inIv_divNat {x : ℝ} {a : Iv} (hx : inIv x a) {d : Nat} (hd : 0 < d) :
    inIv (x / (d : ℝ)) (ivDivNat a d) := by
  have hdR : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hO := one_pos_R
  unfold inIv ivDivNat at *; dsimp only
  have hlo := divFloorNat_le a.1 hd
  have hhi := le_divCeilNat a.2 hd
  constructor
  · have h1 : ((divFloorNat a.1 d : Int) : ℝ) / (ONE : ℝ) ≤ (a.1 : ℝ) / ((ONE : ℝ) * (d : ℝ)) := by
      rw [div_le_div_iff₀ hO (mul_pos hO hdR)]; nlinarith
    have h2 : (a.1 : ℝ) / ((ONE : ℝ) * (d : ℝ)) ≤ x / (d : ℝ) := by
      rw [← div_div]; exact div_le_div_of_nonneg_right hx.1 hdR.le
    exact h1.trans h2
  · have h1 : x / (d : ℝ) ≤ (a.2 : ℝ) / ((ONE : ℝ) * (d : ℝ)) := by
      rw [← div_div]; exact div_le_div_of_nonneg_right hx.2 hdR.le
    have h2 : (a.2 : ℝ) / ((ONE : ℝ) * (d : ℝ)) ≤ ((divCeilNat a.2 d : Int) : ℝ) / (ONE : ℝ) := by
      rw [div_le_div_iff₀ (mul_pos hO hdR) hO]; nlinarith
    exact h1.trans h2

private lemma inIv_divRound {x : ℝ} {lo hi : Int}
    (hlo : (lo : ℝ) / ((ONE : ℝ) * (ONE : ℝ)) ≤ x)
    (hhi : x ≤ (hi : ℝ) / ((ONE : ℝ) * (ONE : ℝ))) :
    inIv x (divFloor lo, divCeil hi) := by
  have hO := one_pos_R
  unfold inIv; dsimp only
  constructor
  · have h1 : ((divFloor lo : Int) : ℝ) / (ONE : ℝ) ≤ (lo : ℝ) / ((ONE : ℝ) * (ONE : ℝ)) := by
      rw [div_le_div_iff₀ hO (mul_pos hO hO)]
      nlinarith [divFloor_le lo]
    exact h1.trans hlo
  · have h2 : (hi : ℝ) / ((ONE : ℝ) * (ONE : ℝ)) ≤ ((divCeil hi : Int) : ℝ) / (ONE : ℝ) := by
      rw [div_le_div_iff₀ (mul_pos hO hO) hO]
      nlinarith [le_divCeil hi]
    exact hhi.trans h2

lemma inIv_mulPos {x y : ℝ} {a c : Iv} (hx : inIv x a) (hy : inIv y c) (hc : 0 ≤ c.1) :
    inIv (x * y) (ivMulPos a c) := by
  have hO := one_pos_R
  have hc1 : 0 ≤ (c.1 : ℝ) / (ONE : ℝ) := div_nonneg (by exact_mod_cast hc) hO.le
  have hy0 : 0 ≤ y := hc1.trans hy.1
  unfold ivMulPos; dsimp only
  apply inIv_divRound
  · split_ifs with ha
    · have ha1 : 0 ≤ (a.1 : ℝ) / (ONE : ℝ) := div_nonneg (by exact_mod_cast ha) hO.le
      have := mul_le_mul hx.1 hy.1 hc1 (ha1.trans hx.1)
      push_cast; rw [← div_mul_div_comm]; exact this
    · have ha1 : (a.1 : ℝ) / (ONE : ℝ) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast (Int.le_of_lt (Int.lt_of_not_ge ha))) hO.le
      have h1 : (a.1 : ℝ) / (ONE : ℝ) * ((c.2 : ℝ) / (ONE : ℝ)) ≤ (a.1 : ℝ) / (ONE : ℝ) * y :=
        mul_le_mul_of_nonpos_left hy.2 ha1
      have h2 : (a.1 : ℝ) / (ONE : ℝ) * y ≤ x * y := mul_le_mul_of_nonneg_right hx.1 hy0
      push_cast; rw [← div_mul_div_comm]; exact h1.trans h2
  · split_ifs with ha
    · have ha2 : 0 ≤ (a.2 : ℝ) / (ONE : ℝ) := div_nonneg (by exact_mod_cast ha) hO.le
      have h1 : x * y ≤ (a.2 : ℝ) / (ONE : ℝ) * y := mul_le_mul_of_nonneg_right hx.2 hy0
      have h2 : (a.2 : ℝ) / (ONE : ℝ) * y ≤ (a.2 : ℝ) / (ONE : ℝ) * ((c.2 : ℝ) / (ONE : ℝ)) :=
        mul_le_mul_of_nonneg_left hy.2 ha2
      push_cast; rw [← div_mul_div_comm]; exact h1.trans h2
    · have ha2 : (a.2 : ℝ) / (ONE : ℝ) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast (Int.le_of_lt (Int.lt_of_not_ge ha))) hO.le
      have h1 : x * y ≤ (a.2 : ℝ) / (ONE : ℝ) * y := mul_le_mul_of_nonneg_right hx.2 hy0
      have h2 : (a.2 : ℝ) / (ONE : ℝ) * y ≤ (a.2 : ℝ) / (ONE : ℝ) * ((c.1 : ℝ) / (ONE : ℝ)) :=
        mul_le_mul_of_nonpos_left hy.1 ha2
      push_cast; rw [← div_mul_div_comm]; exact h1.trans h2

lemma inIv_mul {x y : ℝ} {a b : Iv} (hx : inIv x a) (hy : inIv y b) :
    inIv (x * y) (ivMul a b) := by
  have hO := one_pos_R
  have hO2 : 0 < (ONE : ℝ) * (ONE : ℝ) := mul_pos hO hO
  have hax1 : (a.1 : ℝ) ≤ x * (ONE : ℝ) := (div_le_iff₀ hO).mp hx.1
  have hax2 : x * (ONE : ℝ) ≤ (a.2 : ℝ) := (le_div_iff₀ hO).mp hx.2
  have hby1 : (b.1 : ℝ) ≤ y * (ONE : ℝ) := (div_le_iff₀ hO).mp hy.1
  have hby2 : y * (ONE : ℝ) ≤ (b.2 : ℝ) := (le_div_iff₀ hO).mp hy.2
  have hprod : (x * (ONE : ℝ)) * (y * (ONE : ℝ)) = (x * y) * ((ONE : ℝ) * (ONE : ℝ)) := by ring
  unfold ivMul
  split_ifs with ha1 hb1 hb2 ha2 hb3 hb4 hb5 hb6
  · apply inIv_divRound
    · rw [div_le_iff₀ hO2, ← hprod]; push_cast
      nlinarith only [hax1, hby1, show (0 : ℝ) ≤ (a.1 : ℝ) by exact_mod_cast ha1,
        show (0 : ℝ) ≤ (b.1 : ℝ) by exact_mod_cast hb1]
    · rw [le_div_iff₀ hO2, ← hprod]; push_cast
      nlinarith only [hax1, hax2, hby1, hby2, show (0 : ℝ) ≤ (a.1 : ℝ) by exact_mod_cast ha1,
        show (0 : ℝ) ≤ (b.1 : ℝ) by exact_mod_cast hb1]
  · apply inIv_divRound
    · rw [div_le_iff₀ hO2, ← hprod]; push_cast
      nlinarith only [hax1, hax2, hby1, hby2, show (0 : ℝ) ≤ (a.1 : ℝ) by exact_mod_cast ha1,
        show (b.2 : ℝ) ≤ 0 by exact_mod_cast hb2]
    · rw [le_div_iff₀ hO2, ← hprod]; push_cast
      nlinarith only [hax1, hax2, hby1, hby2, show (0 : ℝ) ≤ (a.1 : ℝ) by exact_mod_cast ha1,
        show (b.2 : ℝ) ≤ 0 by exact_mod_cast hb2]
  · apply inIv_divRound
    · rw [div_le_iff₀ hO2, ← hprod]; push_cast
      nlinarith only [hax1, hax2, hby1, hby2, show (0 : ℝ) ≤ (a.1 : ℝ) by exact_mod_cast ha1,
        show (b.1 : ℝ) < 0 by exact_mod_cast (Int.lt_of_not_ge hb1)]
    · rw [le_div_iff₀ hO2, ← hprod]; push_cast
      nlinarith only [hax1, hax2, hby1, hby2, show (0 : ℝ) ≤ (a.1 : ℝ) by exact_mod_cast ha1,
        show (0 : ℝ) < (b.2 : ℝ) by exact_mod_cast (Int.lt_of_not_ge hb2)]
  · apply inIv_divRound
    · rw [div_le_iff₀ hO2, ← hprod]; push_cast
      nlinarith only [hax1, hax2, hby1, hby2, show (a.2 : ℝ) ≤ 0 by exact_mod_cast ha2,
        show (0 : ℝ) ≤ (b.1 : ℝ) by exact_mod_cast hb3]
    · rw [le_div_iff₀ hO2, ← hprod]; push_cast
      nlinarith only [hax1, hax2, hby1, hby2, show (a.2 : ℝ) ≤ 0 by exact_mod_cast ha2,
        show (0 : ℝ) ≤ (b.1 : ℝ) by exact_mod_cast hb3]
  · apply inIv_divRound
    · rw [div_le_iff₀ hO2, ← hprod]; push_cast
      nlinarith only [hax1, hax2, hby1, hby2, show (a.2 : ℝ) ≤ 0 by exact_mod_cast ha2,
        show (b.2 : ℝ) ≤ 0 by exact_mod_cast hb4]
    · rw [le_div_iff₀ hO2, ← hprod]; push_cast
      nlinarith only [hax1, hax2, hby1, hby2, show (a.2 : ℝ) ≤ 0 by exact_mod_cast ha2,
        show (b.2 : ℝ) ≤ 0 by exact_mod_cast hb4]
  · apply inIv_divRound
    · rw [div_le_iff₀ hO2, ← hprod]; push_cast
      nlinarith only [hax1, hax2, hby1, hby2, show (a.2 : ℝ) ≤ 0 by exact_mod_cast ha2,
        show (0 : ℝ) < (b.2 : ℝ) by exact_mod_cast (Int.lt_of_not_ge hb4)]
    · rw [le_div_iff₀ hO2, ← hprod]; push_cast
      nlinarith only [hax1, hax2, hby1, hby2, show (a.2 : ℝ) ≤ 0 by exact_mod_cast ha2,
        show (b.1 : ℝ) < 0 by exact_mod_cast (Int.lt_of_not_ge hb3)]
  · apply inIv_divRound
    · rw [div_le_iff₀ hO2, ← hprod]; push_cast
      nlinarith only [hax1, hax2, hby1, hby2, show (0 : ℝ) ≤ (b.1 : ℝ) by exact_mod_cast hb5,
        show (a.1 : ℝ) < 0 by exact_mod_cast (Int.lt_of_not_ge ha1)]
    · rw [le_div_iff₀ hO2, ← hprod]; push_cast
      nlinarith only [hax1, hax2, hby1, hby2, show (0 : ℝ) ≤ (b.1 : ℝ) by exact_mod_cast hb5,
        show (0 : ℝ) < (a.2 : ℝ) by exact_mod_cast (Int.lt_of_not_ge ha2)]
  · apply inIv_divRound
    · rw [div_le_iff₀ hO2, ← hprod]; push_cast
      nlinarith only [hax1, hax2, hby1, hby2, show (b.2 : ℝ) ≤ 0 by exact_mod_cast hb6,
        show (0 : ℝ) < (a.2 : ℝ) by exact_mod_cast (Int.lt_of_not_ge ha2)]
    · rw [le_div_iff₀ hO2, ← hprod]; push_cast
      nlinarith only [hax1, hax2, hby1, hby2, show (b.2 : ℝ) ≤ 0 by exact_mod_cast hb6,
        show (a.1 : ℝ) < 0 by exact_mod_cast (Int.lt_of_not_ge ha1)]
  · dsimp only
    apply inIv_divRound
    · rw [div_le_iff₀ hO2, ← hprod]
      have hb1n : (b.1 : ℝ) < 0 := by exact_mod_cast (Int.lt_of_not_ge hb5)
      have hb2p : 0 < (b.2 : ℝ) := by exact_mod_cast (Int.lt_of_not_ge hb6)
      have h_all : min ((a.1 : ℝ) * (b.2 : ℝ)) ((a.2 : ℝ) * (b.1 : ℝ)) ≤
          (x * (ONE : ℝ)) * (y * (ONE : ℝ)) := by
        rcases le_total 0 (x * (ONE : ℝ)) with hx0 | hx0
        · exact (min_le_right _ _).trans (by nlinarith only [hx0, hax2, hby1, hb1n])
        · exact (min_le_left _ _).trans (by nlinarith only [hx0, hax1, hby2, hb2p])
      split_ifs with h12
      · push_cast
        have hle : (a.1 : ℝ) * (b.2 : ℝ) ≤ (a.2 : ℝ) * (b.1 : ℝ) := by exact_mod_cast h12
        rwa [min_eq_left hle] at h_all
      · push_cast
        have hle : (a.2 : ℝ) * (b.1 : ℝ) ≤ (a.1 : ℝ) * (b.2 : ℝ) := by
          exact_mod_cast (Int.le_of_lt (Int.lt_of_not_ge h12))
        rwa [min_eq_right hle] at h_all
    · rw [le_div_iff₀ hO2, ← hprod]
      have ha2p : 0 < (a.2 : ℝ) := by exact_mod_cast (Int.lt_of_not_ge ha2)
      have hb2p : 0 < (b.2 : ℝ) := by exact_mod_cast (Int.lt_of_not_ge hb6)
      have h_all : (x * (ONE : ℝ)) * (y * (ONE : ℝ)) ≤
          max ((a.1 : ℝ) * (b.1 : ℝ)) ((a.2 : ℝ) * (b.2 : ℝ)) := by
        rcases le_total 0 (x * (ONE : ℝ)) with hx0 | hx0
        · rcases le_total 0 (y * (ONE : ℝ)) with hy0 | hy0
          · have hle : (x * (ONE : ℝ)) * (y * (ONE : ℝ)) ≤ (a.2 : ℝ) * (b.2 : ℝ) := by
              nlinarith only [hx0, hy0, hax2, hby2]
            exact hle.trans (le_max_right _ _)
          · have hle : (x * (ONE : ℝ)) * (y * (ONE : ℝ)) ≤ (a.2 : ℝ) * (b.2 : ℝ) := by
              nlinarith only [hx0, hy0, ha2p, hb2p]
            exact hle.trans (le_max_right _ _)
        · rcases le_total 0 (y * (ONE : ℝ)) with hy0 | hy0
          · have hle : (x * (ONE : ℝ)) * (y * (ONE : ℝ)) ≤ (a.2 : ℝ) * (b.2 : ℝ) := by
              nlinarith only [hx0, hy0, ha2p, hb2p]
            exact hle.trans (le_max_right _ _)
          · have hle : (x * (ONE : ℝ)) * (y * (ONE : ℝ)) ≤ (a.1 : ℝ) * (b.1 : ℝ) := by
              nlinarith only [hx0, hy0, hax1, hby1]
            exact hle.trans (le_max_left _ _)
      split_ifs with h34
      · push_cast
        have hle : (a.2 : ℝ) * (b.2 : ℝ) ≤ (a.1 : ℝ) * (b.1 : ℝ) := by exact_mod_cast h34
        rwa [max_eq_left hle] at h_all
      · push_cast
        have hle : (a.1 : ℝ) * (b.1 : ℝ) ≤ (a.2 : ℝ) * (b.2 : ℝ) := by
          exact_mod_cast (Int.le_of_lt (Int.lt_of_not_ge h34))
        rwa [max_eq_right hle] at h_all

lemma inIv_sq {x : ℝ} {a : Iv} (hx : inIv x a) : inIv (x ^ 2) (ivSq a) := by
  have hO := one_pos_R
  have hO2 : 0 < (ONE : ℝ) * (ONE : ℝ) := mul_pos hO hO
  have hax1 : (a.1 : ℝ) ≤ x * (ONE : ℝ) := (div_le_iff₀ hO).mp hx.1
  have hax2 : x * (ONE : ℝ) ≤ (a.2 : ℝ) := (le_div_iff₀ hO).mp hx.2
  have hsq : (x * (ONE : ℝ)) * (x * (ONE : ℝ)) = x ^ 2 * ((ONE : ℝ) * (ONE : ℝ)) := by ring
  unfold ivSq
  split_ifs with ha1 ha2 hm
  · apply inIv_divRound
    · rw [div_le_iff₀ hO2, ← hsq]; push_cast
      nlinarith only [hax1, show (0 : ℝ) ≤ (a.1 : ℝ) by exact_mod_cast ha1]
    · rw [le_div_iff₀ hO2, ← hsq]; push_cast
      nlinarith only [hax1, hax2, show (0 : ℝ) ≤ (a.1 : ℝ) by exact_mod_cast ha1]
  · apply inIv_divRound
    · rw [div_le_iff₀ hO2, ← hsq]; push_cast
      nlinarith only [hax2, show (a.2 : ℝ) ≤ 0 by exact_mod_cast ha2]
    · rw [le_div_iff₀ hO2, ← hsq]; push_cast
      nlinarith only [hax1, hax2, show (a.2 : ℝ) ≤ 0 by exact_mod_cast ha2]
  · dsimp only
    constructor
    · simp only [Int.cast_zero, zero_div]; positivity
    · have hma : (a.2 : ℝ) ≤ -(a.1 : ℝ) := by exact_mod_cast hm
      have h1 : x ^ 2 ≤ ((-a.1 * -a.1 : Int) : ℝ) / ((ONE : ℝ) * (ONE : ℝ)) := by
        rw [le_div_iff₀ hO2, ← hsq]; push_cast; nlinarith only [hax1, hax2, hma]
      exact (inIv_divRound (x := x ^ 2) (lo := 0) (hi := -a.1 * -a.1)
        (by simp; positivity) h1).2
  · dsimp only
    constructor
    · simp only [Int.cast_zero, zero_div]; positivity
    · have hma : -(a.1 : ℝ) ≤ (a.2 : ℝ) := by
        exact_mod_cast (Int.le_of_lt (Int.lt_of_not_ge hm))
      have h1 : x ^ 2 ≤ ((a.2 * a.2 : Int) : ℝ) / ((ONE : ℝ) * (ONE : ℝ)) := by
        rw [le_div_iff₀ hO2, ← hsq]; push_cast; nlinarith only [hax1, hax2, hma]
      exact (inIv_divRound (x := x ^ 2) (lo := 0) (hi := a.2 * a.2)
        (by simp; positivity) h1).2

lemma inIv_invPos {x : ℝ} {a : Iv} (hx : inIv x a) (ha : a.1 > 0) :
    inIv x⁻¹ (ivInvPos a) := by
  have hO := one_pos_R
  have ha1p : 0 < (a.1 : ℝ) := by exact_mod_cast ha
  have ha12 : a.1 ≤ a.2 := inIv_le hx
  have ha2p : 0 < (a.2 : ℝ) := by exact_mod_cast (Int.lt_of_lt_of_le ha ha12)
  have hxpos : 0 < x := lt_of_lt_of_le (div_pos ha1p hO) hx.1
  have hal_eq : (a.1.natAbs : ℝ) = (a.1 : ℝ) := by
    have : (a.1.natAbs : Int) = a.1 := Int.natAbs_of_nonneg (Int.le_of_lt ha)
    rw [← Int.cast_natCast, this]
  have hah_eq : (a.2.natAbs : ℝ) = (a.2 : ℝ) := by
    have : (a.2.natAbs : Int) = a.2 := Int.natAbs_of_nonneg (Int.le_of_lt (Int.lt_of_lt_of_le ha ha12))
    rw [← Int.cast_natCast, this]
  have hal_pos : 0 < a.1.natAbs := Int.natAbs_pos.mpr (ne_of_gt ha)
  have hOsq : (ONE_SQ_NAT : ℝ) = (ONE : ℝ) * (ONE : ℝ) := by unfold ONE_SQ_NAT ONE; norm_num
  unfold ivInvPos; simp only [ha, ↓reduceIte]; unfold inIv; dsimp only
  constructor
  · have hdiv : (ONE_SQ_NAT / a.2.natAbs : ℕ) * a.2.natAbs ≤ ONE_SQ_NAT := Nat.div_mul_le_self _ _
    have hdivR : ((ONE_SQ_NAT / a.2.natAbs : ℕ) : ℝ) * (a.2 : ℝ) ≤ (ONE : ℝ) * (ONE : ℝ) := by
      rw [← hah_eq, ← hOsq]; exact_mod_cast hdiv
    have h1 : ((Int.ofNat (ONE_SQ_NAT / a.2.natAbs) : Int) : ℝ) / (ONE : ℝ) ≤ (ONE : ℝ) / (a.2 : ℝ) := by
      rw [div_le_div_iff₀ hO ha2p, Int.ofNat_eq_natCast, Int.cast_natCast]; exact hdivR
    have h2 : (ONE : ℝ) / (a.2 : ℝ) ≤ x⁻¹ := by
      rw [← inv_div]; exact inv_anti₀ hxpos hx.2
    exact h1.trans h2
  · have hdiv : ONE_SQ_NAT ≤ ((ONE_SQ_NAT + a.1.natAbs - 1) / a.1.natAbs) * a.1.natAbs := by
      have hlt := Nat.lt_div_mul_add (a := ONE_SQ_NAT + a.1.natAbs - 1) hal_pos
      omega
    have hdivR : (ONE : ℝ) * (ONE : ℝ) ≤ (((ONE_SQ_NAT + a.1.natAbs - 1) / a.1.natAbs : ℕ) : ℝ) * (a.1 : ℝ) := by
      rw [← hal_eq, ← hOsq]; exact_mod_cast hdiv
    have h1 : x⁻¹ ≤ (ONE : ℝ) / (a.1 : ℝ) := by
      rw [← inv_div]; exact inv_anti₀ (div_pos ha1p hO) hx.1
    have h2 : (ONE : ℝ) / (a.1 : ℝ) ≤ ((Int.ofNat ((ONE_SQ_NAT + a.1.natAbs - 1) / a.1.natAbs) : Int) : ℝ) / (ONE : ℝ) := by
      rw [div_le_div_iff₀ ha1p hO, Int.ofNat_eq_natCast, Int.cast_natCast]; exact hdivR
    exact h1.trans h2

lemma inIv_inv {x : ℝ} {a : Iv} (hx : inIv x a) (hne : a.1 > 0 ∨ a.2 < 0) :
    inIv x⁻¹ (ivInv a) := by
  unfold ivInv
  rcases hne with hpos | hneg
  · simp only [hpos, ↓reduceIte]; exact inIv_invPos hx hpos
  · have hnot : ¬ (a.1 > 0) := by
      have h12 := inIv_le hx; omega
    simp only [hnot, hneg, ↓reduceIte]
    have hnx := inIv_neg hx
    have hnpos : (ivNeg a).1 > 0 := by unfold ivNeg; omega
    have hinv := inIv_invPos hnx hnpos
    have := inIv_neg hinv
    simpa [inv_neg] using this

lemma inIv_div {x y : ℝ} {a b : Iv} (hx : inIv x a) (hy : inIv y b) (hne : b.1 > 0 ∨ b.2 < 0) :
    inIv (x / y) (ivDiv a b) := by
  rw [div_eq_mul_inv]
  exact inIv_mul hx (inIv_inv hy hne)

lemma inIv_sqrt {x : ℝ} {a : Iv} (hx : inIv x a) (ha : a.1 ≥ 0) :
    inIv (Real.sqrt x) (ivSqrt a) := by
  have hO := one_pos_R
  have ha12 : a.1 ≤ a.2 := inIv_le hx
  have ha2_nn : 0 ≤ a.2 := Int.le_trans ha ha12
  have hal_eq : (a.1.natAbs : ℝ) = (a.1 : ℝ) := by
    have : (a.1.natAbs : Int) = a.1 := Int.natAbs_of_nonneg ha
    rw [← Int.cast_natCast, this]
  have hah_eq : (a.2.natAbs : ℝ) = (a.2 : ℝ) := by
    have : (a.2.natAbs : Int) = a.2 := Int.natAbs_of_nonneg ha2_nn
    rw [← Int.cast_natCast, this]
  have hON : (ONE_NAT : ℝ) = (ONE : ℝ) := by unfold ONE_NAT ONE; norm_num
  unfold ivSqrt; simp only [ha, ↓reduceIte]; unfold inIv; dsimp only
  constructor
  · set nlo := a.1.natAbs * ONE_NAT
    set r0 := isqrtNewton nlo
    set rlo := if r0 * r0 ≤ nlo then r0 else 0
    have hsq : rlo ^ 2 ≤ nlo := by
      dsimp only [rlo]; split_ifs with h
      · rw [sq]; exact h
      · simp
    have hsqR : (rlo : ℝ) ^ 2 ≤ (a.1 : ℝ) * (ONE : ℝ) := by
      rw [← hal_eq, ← hON]; exact_mod_cast hsq
    have h1 : (((Int.ofNat rlo : Int) : ℝ) / (ONE : ℝ)) ^ 2 ≤ x := by
      rw [Int.ofNat_eq_natCast, Int.cast_natCast, div_pow]
      calc (rlo : ℝ) ^ 2 / (ONE : ℝ) ^ 2
          ≤ ((a.1 : ℝ) * (ONE : ℝ)) / (ONE : ℝ) ^ 2 := div_le_div_of_nonneg_right hsqR (by positivity)
        _ = (a.1 : ℝ) / (ONE : ℝ) := by field_simp [hO.ne']
        _ ≤ x := hx.1
    have h2 := Real.sqrt_le_sqrt h1
    rw [Int.ofNat_eq_natCast, Int.cast_natCast] at h2 ⊢
    rwa [Real.sqrt_sq (div_nonneg (Nat.cast_nonneg _) hO.le)] at h2
  · set nhi := a.2.natAbs * ONE_NAT
    set r1 := isqrtNewton nhi
    set rhi := if nhi ≤ r1 * r1 then r1 else if nhi ≤ (r1 + 1) * (r1 + 1) then r1 + 1 else nhi + 1
    have hge : nhi ≤ rhi ^ 2 := by
      dsimp only [rhi]; split_ifs with h1 h2
      · rw [sq]; exact h1
      · rw [sq]; exact h2
      · rw [sq]; nlinarith
    have hgeR : (a.2 : ℝ) * (ONE : ℝ) ≤ (rhi : ℝ) ^ 2 := by
      rw [← hah_eq, ← hON]; exact_mod_cast hge
    have h1 : x ≤ (((Int.ofNat rhi : Int) : ℝ) / (ONE : ℝ)) ^ 2 := by
      rw [Int.ofNat_eq_natCast, Int.cast_natCast, div_pow]
      calc x ≤ (a.2 : ℝ) / (ONE : ℝ) := hx.2
        _ = ((a.2 : ℝ) * (ONE : ℝ)) / (ONE : ℝ) ^ 2 := by field_simp [hO.ne']
        _ ≤ ((rhi : ℝ) ^ 2) / (ONE : ℝ) ^ 2 := div_le_div_of_nonneg_right hgeR (by positivity)
    have h2 := Real.sqrt_le_sqrt h1
    rw [Int.ofNat_eq_natCast, Int.cast_natCast] at h2 ⊢
    rwa [Real.sqrt_sq (div_nonneg (Nat.cast_nonneg _) hO.le)] at h2


lemma sqrt3_in_S3_IV : inIv (Real.sqrt 3) S3_IV := by
  have hs3_nn : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
  have hs3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  unfold inIv S3_IV ONE; dsimp only; push_cast
  have h1 : ((1732050807568877293527446341505872366942805253810 : ℝ) / 1000000000000000000000000000000000000000000000000) ^ 2 ≤ 3 := by norm_num
  have h2 : (3 : ℝ) ≤ ((1732050807568877293527446341505872366942805253811 : ℝ) / 1000000000000000000000000000000000000000000000000) ^ 2 := by norm_num
  constructor
  · nlinarith only [hs3_nn, hs3_sq, h1]
  · nlinarith only [hs3_nn, hs3_sq, h2]

lemma sqrt3_half_in_S3H_IV : inIv (Real.sqrt 3 / 2) S3H_IV := by
  have h := sqrt3_in_S3_IV
  unfold inIv S3_IV S3H_IV ONE at *; dsimp only at *; push_cast at *
  constructor <;> linarith

lemma inVec2_add {p q : Plane} {a b : Vec2Iv} (hp : inVec2 p a) (hq : inVec2 q b) :
    inVec2 (p + q) (v2Add a b) :=
  ⟨by simpa [v2Add] using inIv_add hp.1 hq.1, by simpa [v2Add] using inIv_add hp.2 hq.2⟩

lemma inVec2_sub {p q : Plane} {a b : Vec2Iv} (hp : inVec2 p a) (hq : inVec2 q b) :
    inVec2 (p - q) (v2Sub a b) :=
  ⟨by simpa [v2Sub] using inIv_sub hp.1 hq.1, by simpa [v2Sub] using inIv_sub hp.2 hq.2⟩

lemma inVec2_scale {c : ℝ} {p : Plane} {ic : Iv} {a : Vec2Iv} (hc : inIv c ic) (hp : inVec2 p a) :
    inVec2 ((c : ℂ) * p) (v2Scale ic a) :=
  ⟨by simpa [v2Scale, Complex.mul_re] using inIv_mul hc hp.1,
   by simpa [v2Scale, Complex.mul_im] using inIv_mul hc hp.2⟩

lemma inIv_v2Dot {p q : Plane} {a b : Vec2Iv} (hp : inVec2 p a) (hq : inVec2 q b) :
    inIv (dot2 p q) (v2Dot a b) :=
  inIv_add (inIv_mul hp.1 hq.1) (inIv_mul hp.2 hq.2)

lemma inIv_v2Cross {p q : Plane} {a b : Vec2Iv} (hp : inVec2 p a) (hq : inVec2 q b) :
    inIv (cross2 p q) (v2Cross a b) :=
  inIv_sub (inIv_mul hp.1 hq.2) (inIv_mul hp.2 hq.1)

lemma inIv_v2Dist2 {p q : Plane} {a b : Vec2Iv} (hp : inVec2 p a) (hq : inVec2 q b) :
    inIv (‖p - q‖ ^ 2) (v2Dist2 a b) := by
  have heq : ‖p - q‖ ^ 2 = (p.re - q.re) ^ 2 + (p.im - q.im) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im]; ring
  rw [heq]
  exact inIv_add (inIv_sq (inIv_sub hp.1 hq.1)) (inIv_sq (inIv_sub hp.2 hq.2))

lemma inVec2_refl60 {p : Plane} {a : Vec2Iv} (hp : inVec2 p a) :
    inVec2 (reflIso (Real.pi / 3) p) (v2Refl60 a) := by
  have hcos : Real.cos (2 * (Real.pi / 3)) = -(1 / 2 : ℝ) := by
    rw [show 2 * (Real.pi / 3) = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub, Real.cos_pi_div_three]
  have hsin : Real.sin (2 * (Real.pi / 3)) = Real.sqrt 3 / 2 := by
    rw [show 2 * (Real.pi / 3) = Real.pi - Real.pi / 3 by ring, Real.sin_pi_sub, Real.sin_pi_div_three]
  have hre : (reflIso (Real.pi / 3) p).re = -(p.re / ((2 : Nat) : ℝ)) + p.im * (Real.sqrt 3 / 2) := by
    rw [reflIso_apply]
    simp only [Complex.mul_re, unitVec_re, unitVec_im, Complex.conj_re, Complex.conj_im, hcos, hsin]
    push_cast; ring
  have him : (reflIso (Real.pi / 3) p).im = p.re * (Real.sqrt 3 / 2) + p.im / ((2 : Nat) : ℝ) := by
    rw [reflIso_apply]
    simp only [Complex.mul_im, unitVec_re, unitVec_im, Complex.conj_re, Complex.conj_im, hcos, hsin]
    push_cast; ring
  have hs3h_nn : 0 ≤ S3H_IV.1 := by unfold S3H_IV; decide
  refine ⟨?_, ?_⟩
  · rw [hre]
    exact inIv_add (inIv_neg (inIv_divNat hp.1 (by decide : 0 < 2)))
      (inIv_mulPos hp.2 sqrt3_half_in_S3H_IV hs3h_nn)
  · rw [him]
    exact inIv_add (inIv_mulPos hp.1 sqrt3_half_in_S3H_IV hs3h_nn)
      (inIv_divNat hp.2 (by decide : 0 < 2))

lemma lineInterIv_sound {n1 n2 p : Plane} {d1 d2 : ℝ}
    {in1 in2 : Vec2Iv} {id1 id2 : Iv}
    (hn1 : inVec2 n1 in1) (hd1 : inIv d1 id1)
    (hn2 : inVec2 n2 in2) (hd2 : inIv d2 id2)
    (hp1 : dot2 n1 p = d1) (hp2 : dot2 n2 p = d2)
    (hok : (lineInterIv in1 id1 in2 id2).2 = true) :
    inVec2 p (lineInterIv in1 id1 in2 id2).1 := by
  set detIv := v2Cross in1 in2
  have hnz : ¬ (detIv.1 ≤ 0 && detIv.2 ≥ 0) = true := by
    intro hbad
    unfold lineInterIv at hok
    simp only [detIv, hbad, ↓reduceIte] at hok
    cases hok
  have hdet_ne : detIv.1 > 0 ∨ detIv.2 < 0 := by
    have : ¬ (detIv.1 ≤ 0 ∧ detIv.2 ≥ 0) := by simpa using hnz
    omega
  have hdet_in : inIv (cross2 n1 n2) detIv := inIv_v2Cross hn1 hn2
  have hdetR_ne : cross2 n1 n2 ≠ 0 := by
    rcases hdet_ne with hpos | hneg
    · have : (0 : ℝ) < (detIv.1 : ℝ) / (ONE : ℝ) := div_pos (by exact_mod_cast hpos) one_pos_R
      linarith [hdet_in.1]
    · have : (detIv.2 : ℝ) / (ONE : ℝ) < 0 := div_neg_of_neg_of_pos (by exact_mod_cast hneg) one_pos_R
      linarith [hdet_in.2]
  have hpx_eq : p.re = (d1 * n2.im - d2 * n1.im) * (cross2 n1 n2)⁻¹ := by
    have hcr : (cross2 n1 n2) * p.re = d1 * n2.im - d2 * n1.im := by
      rw [← hp1, ← hp2]; unfold dot2 cross2; ring
    field_simp [hdetR_ne]; linarith
  have hpy_eq : p.im = (n1.re * d2 - n2.re * d1) * (cross2 n1 n2)⁻¹ := by
    have hcr : (cross2 n1 n2) * p.im = n1.re * d2 - n2.re * d1 := by
      rw [← hp1, ← hp2]; unfold dot2 cross2; ring
    field_simp [hdetR_ne]; linarith
  unfold lineInterIv
  simp only [detIv, hnz]
  have hidet := inIv_inv hdet_in hdet_ne
  refine ⟨?_, ?_⟩
  · rw [hpx_eq]
    exact inIv_mul (inIv_sub (inIv_mul hd1 hn2.2) (inIv_mul hd2 hn1.2)) hidet
  · rw [hpy_eq]
    exact inIv_mul (inIv_sub (inIv_mul hn1.1 hd2) (inIv_mul hn2.1 hd1)) hidet


end C13b
