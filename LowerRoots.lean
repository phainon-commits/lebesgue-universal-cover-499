import LebesgueCover.Defs
import Mathlib.Tactic.NormNum

/-!
# Closed root boxes for the 55-block lower certificate

The entries below are the H8C directory, in its original order. The two
optional trial numbers are global (four plus the local index). Each endpoint
is in units of 1/8192. An axis record (l,r,d,k) represents the two numerators
(l*2^d + (r-l)*j)*2^(8-d), j = k,k+1. Every directory depth is at most 8.
The uncompressed 55 × 76 byte table has SHA-256
d3dc70c2ffaa877cb6d34c4e510e8b8f551c7479d7146b554c085defe3e20ee9.

Theorems here are about the printed table. Decoding and comparison against
a binary file are separate from these kernel-checked implications.
-/

namespace C13b.LowerRoots

abbrev Bounds := ℤ × ℤ

structure Row where
  leftSlot : Fin 24
  rightSlot : Fin 24
  tx : Bounds
  ty : Bounds
  rest : Fin 6 → Bounds

def six (a b c d e f : Bounds) (j : Fin 6) : Bounds :=
  match j.val with
  | 0 => a
  | 1 => b
  | 2 => c
  | 3 => d
  | 4 => e
  | _ => f

def rows : List Row := [
  ⟨4, 5, (0, 4096), (0, 4096),
    fun _ => (0, 8192)⟩,
  ⟨4, 5, (4096, 8192), (0, 4096),
    fun _ => (0, 8192)⟩,
  ⟨4, 5, (0, 4096), (4096, 8192),
    fun _ => (0, 8192)⟩,
  ⟨4, 5, (4096, 8192), (4096, 8192),
    fun _ => (0, 8192)⟩,
  ⟨4, 5, (8192, 8320), (0, 8192),
    fun _ => (0, 8192)⟩,
  ⟨4, 5, (-128, 0), (0, 8192),
    fun _ => (0, 8192)⟩,
  ⟨4, 5, (0, 8192), (8192, 8320),
    fun _ => (0, 8192)⟩,
  ⟨4, 5, (0, 8192), (-128, 0),
    fun _ => (0, 8192)⟩,
  ⟨4, 5, (8192, 8320), (8192, 8320),
    fun _ => (0, 8192)⟩,
  ⟨4, 5, (-128, 0), (8192, 8320),
    fun _ => (0, 8192)⟩,
  ⟨4, 5, (8192, 8320), (-128, 0),
    fun _ => (0, 8192)⟩,
  ⟨4, 5, (-128, 0), (-128, 0),
    fun _ => (0, 8192)⟩,
  ⟨6, 4, (2048, 6144), (2048, 6144),
    six (0, 4096) (4608, 5120) (3072, 5120) (5120, 7168) (3072, 5120) (3072, 5120)⟩,
  ⟨7, 4, (3072, 5120), (3072, 5120),
    six (4096, 8192) (4096, 5120) (3072, 4096) (5120, 7168) (3072, 5120) (3072, 4096)⟩,
  ⟨6, 4, (2048, 6144), (2048, 6144),
    six (0, 4096) (4608, 5120) (3072, 5120) (1024, 3072) (3072, 5120) (3072, 5120)⟩,
  ⟨6, 4, (3072, 5120), (3072, 5120),
    six (0, 4096) (4352, 4608) (3584, 4096) (5120, 7168) (4096, 4608) (3072, 4096)⟩,
  ⟨7, 4, (3072, 5120), (2048, 3072),
    six (4096, 8192) (4096, 5120) (3072, 4096) (5120, 7168) (3072, 5120) (3072, 4096)⟩,
  ⟨7, 4, (3072, 5120), (3072, 5120),
    six (4096, 8192) (4096, 5120) (3072, 4096) (7168, 8192) (3072, 5120) (3072, 4096)⟩,
  ⟨8, 9, (2048, 6144), (3072, 4096),
    six (0, 4096) (4608, 4864) (3584, 3712) (5120, 7168) (4096, 4608) (3584, 4096)⟩,
  ⟨10, 4, (2048, 6144), (3072, 4096),
    six (0, 4096) (4608, 4864) (3584, 3840) (6144, 7168) (4096, 4608) (3328, 3584)⟩,
  ⟨11, 9, (4096, 6144), (3072, 4096),
    six (0, 4096) (4608, 4864) (3712, 3840) (6144, 7168) (4096, 4608) (3584, 3712)⟩,
  ⟨10, 4, (3072, 4096), (3072, 4096),
    six (0, 4096) (4608, 4736) (3712, 3840) (6144, 7168) (4096, 4608) (3584, 3712)⟩,
  ⟨12, 4, (3072, 4096), (2048, 4096),
    six (4096, 8192) (4096, 4608) (3328, 3584) (6144, 8192) (4096, 4608) (3072, 4096)⟩,
  ⟨10, 4, (2048, 4096), (3072, 4096),
    six (0, 4096) (4096, 4608) (3584, 3840) (5120, 6144) (3840, 4096) (3584, 4096)⟩,
  ⟨13, 4, (2048, 4096), (3584, 4096),
    six (0, 4096) (4352, 4608) (3584, 4096) (5120, 6144) (3584, 4096) (3328, 3584)⟩,
  ⟨13, 4, (3072, 4096), (3072, 4096),
    six (0, 8192) (4608, 4736) (3328, 3456) (6144, 8192) (3840, 4096) (3072, 4096)⟩,
  ⟨12, 4, (3072, 4096), (3072, 4096),
    six (0, 8192) (4608, 4736) (3456, 3584) (6144, 8192) (3840, 4096) (3072, 4096)⟩,
  ⟨12, 4, (3072, 4096), (3072, 4096),
    six (6144, 8192) (4608, 4736) (3584, 4096) (6144, 8192) (4096, 4608) (3584, 4096)⟩,
  ⟨10, 4, (2048, 4096), (3072, 3584),
    six (0, 4096) (4352, 4608) (3584, 3840) (5120, 6144) (3584, 4096) (3328, 3584)⟩,
  ⟨10, 4, (4096, 5120), (3072, 4096),
    six (0, 8192) (4736, 4864) (3584, 3840) (7168, 8192) (4096, 4608) (3712, 3840)⟩,
  ⟨11, 9, (3584, 4096), (4096, 5120),
    six (4096, 8192) (4608, 4736) (3584, 4096) (7168, 7680) (4352, 4608) (3584, 4096)⟩,
  ⟨10, 4, (2048, 6144), (3072, 4096),
    six (2048, 4096) (4608, 4736) (3712, 3776) (6144, 7168) (4096, 4608) (3712, 3840)⟩,
  ⟨14, 5, (2048, 6144), (3072, 4096),
    six (2048, 4096) (4608, 4736) (3776, 3840) (6144, 7168) (4096, 4608) (3712, 3840)⟩,
  ⟨15, 8, (3072, 4096), (3072, 4096),
    six (2048, 4096) (4608, 4736) (3584, 4096) (7168, 7680) (4096, 4608) (3584, 3840)⟩,
  ⟨10, 4, (4096, 5120), (3584, 4096),
    six (0, 8192) (4608, 4736) (3712, 3840) (7168, 7680) (4096, 4608) (3776, 3840)⟩,
  ⟨16, 6, (4096, 5120), (3584, 4096),
    six (0, 4096) (4608, 4736) (3712, 3840) (7168, 7680) (4096, 4608) (3712, 3776)⟩,
  ⟨17, 4, (4096, 4608), (4096, 4608),
    six (0, 8192) (4608, 4864) (3584, 3840) (7168, 7680) (4096, 4608) (3584, 4096)⟩,
  ⟨14, 6, (3072, 4096), (3072, 4096),
    six (0, 4096) (4736, 4864) (3840, 4096) (7168, 8192) (4096, 4608) (3584, 3840)⟩,
  ⟨18, 19, (3072, 4096), (3072, 4096),
    six (0, 4096) (4800, 4864) (3584, 3712) (6144, 8192) (4096, 4608) (3584, 3840)⟩,
  ⟨7, 4, (4096, 5120), (4096, 4608),
    six (4096, 8192) (4608, 4864) (3456, 3584) (7168, 7680) (4096, 4608) (3584, 3840)⟩,
  ⟨20, 19, (3072, 4096), (3072, 4096),
    six (0, 4096) (4736, 4800) (3584, 3712) (7168, 8192) (4096, 4608) (3584, 3840)⟩,
  ⟨17, 4, (3072, 4096), (3072, 4096),
    six (0, 4096) (4352, 4608) (3712, 3840) (6144, 7168) (4096, 4352) (3584, 3840)⟩,
  ⟨21, 13, (4096, 4608), (3072, 4096),
    six (0, 8192) (4608, 4864) (3584, 4096) (7168, 7680) (4352, 4480) (3584, 3712)⟩,
  ⟨21, 13, (4096, 4608), (3072, 4096),
    six (0, 8192) (4608, 4864) (3584, 4096) (7168, 7424) (4480, 4608) (3584, 3712)⟩,
  ⟨8, 22, (3072, 4096), (3072, 4096),
    six (2048, 4096) (4352, 4608) (3712, 3840) (6144, 6656) (4096, 4352) (3328, 3584)⟩,
  ⟨10, 4, (3072, 4096), (3072, 4096),
    six (0, 4096) (4736, 4800) (3712, 3840) (7168, 8192) (4096, 4608) (3584, 3712)⟩,
  ⟨18, 19, (3072, 5120), (3072, 5120),
    six (2048, 4096) (4352, 4608) (3712, 3840) (6144, 7168) (4352, 4608) (3584, 4096)⟩,
  ⟨21, 13, (3072, 5120), (3072, 5120),
    six (3072, 4096) (4352, 4608) (3712, 3840) (6144, 7168) (4352, 4480) (3456, 3584)⟩,
  ⟨11, 9, (3072, 4096), (3584, 4096),
    six (0, 4096) (4800, 4864) (3712, 3840) (7168, 8192) (4096, 4608) (3584, 3712)⟩,
  ⟨6, 4, (3072, 4096), (3072, 3584),
    six (0, 4096) (4352, 4608) (3840, 4096) (5632, 6144) (3968, 4096) (3456, 3584)⟩,
  ⟨23, 21, (3072, 4096), (3072, 4096),
    six (0, 8192) (4608, 4672) (3456, 3584) (6144, 8192) (4096, 4608) (3584, 3840)⟩,
  ⟨14, 6, (3072, 4096), (3072, 4096),
    six (0, 4096) (4736, 4768) (3712, 3840) (7168, 8192) (4352, 4608) (3712, 3840)⟩,
  ⟨15, 8, (3072, 4096), (3072, 4096),
    six (0, 4096) (4768, 4800) (3776, 3840) (7168, 8192) (4352, 4608) (3712, 3840)⟩,
  ⟨12, 4, (3072, 4096), (3072, 4096),
    six (4096, 8192) (4352, 4608) (3584, 3840) (7168, 7680) (4096, 4608) (3584, 4096)⟩,
  ⟨21, 13, (4096, 5120), (4096, 4608),
    six (4096, 8192) (4096, 4608) (3456, 3584) (6144, 8192) (4096, 4608) (3584, 3840)⟩]

theorem rows_length : rows.length = 55 := rfl

def entry (i : Fin 55) : Row :=
  rows.get ⟨i.val, by rw [rows_length]; exact i.isLt⟩

structure Common where
  x : ℝ
  y : ℝ
  rest : Fin 6 → ℝ

def holds (a : Bounds) (x : ℝ) : Prop :=
  (a.1 : ℝ) ≤ 8192 * x ∧ 8192 * x ≤ (a.2 : ℝ)

def region (i : Fin 55) : Set Common :=
  {p | holds (entry i).tx p.x ∧ holds (entry i).ty p.y ∧
    ∀ j, holds ((entry i).rest j) (p.rest j)}

def unitSix (w : Fin 6 → ℝ) : Prop :=
  ∀ j, 0 ≤ w j ∧ w j ≤ 1

theorem zone {x : ℝ} (h : holds (-128, 8320) x) :
    holds (0, 8192) x ∨ holds (8192, 8320) x ∨ holds (-128, 0) x := by
  norm_num [holds] at h ⊢
  rcases le_total (8192 * x) 0 with hl | hl
  · right
    right
    constructor <;> linarith
  rcases le_total (8192 * x) 8192 with hu | hu
  · left
    constructor <;> linarith
  · right
    left
    constructor <;> linarith

theorem halve {x : ℝ} (h : holds (0, 8192) x) :
    holds (0, 4096) x ∨ holds (4096, 8192) x := by
  norm_num [holds] at h ⊢
  rcases le_total (8192 * x) 4096 with hl | hl
  · left
    constructor <;> linarith
  · right
    constructor <;> linarith

/-- The central square is divided into four halves-by-halves. The four side
    strips and four corners include their shared edges. -/
theorem twelve_cover (p : Common) (hx : holds (-128, 8320) p.x)
    (hy : holds (-128, 8320) p.y) (hz : unitSix p.rest) :
    ∃ i : Fin 55, i.val < 12 ∧ p ∈ region i := by
  have endSix : ∀ j, holds (0, 8192) (p.rest j) := by
    intro j
    obtain ⟨h₀, h₁⟩ := hz j
    norm_num [holds]
    constructor <;> linarith
  have put (i : Fin 55) (hi : i.val < 12)
      (hu : holds (entry i).tx p.x) (hv : holds (entry i).ty p.y)
      (hw : ∀ j, holds ((entry i).rest j) (p.rest j)) :
      ∃ r : Fin 55, r.val < 12 ∧ p ∈ region r :=
    ⟨i, hi, hu, hv, hw⟩
  rcases zone hx with x | x | x <;> rcases zone hy with y | y | y
  · rcases halve x with u | u <;> rcases halve y with v | v
    · exact put 0 (by decide) u v endSix
    · exact put 2 (by decide) u v endSix
    · exact put 1 (by decide) u v endSix
    · exact put 3 (by decide) u v endSix
  · exact put 6 (by decide) x y endSix
  · exact put 7 (by decide) x y endSix
  · exact put 4 (by decide) x y endSix
  · exact put 8 (by decide) x y endSix
  · exact put 10 (by decide) x y endSix
  · exact put 5 (by decide) x y endSix
  · exact put 9 (by decide) x y endSix
  · exact put 11 (by decide) x y endSix

/-- Inverse of the search coordinate t = (7/100) (2 x - 1). -/
noncomputable def normalize (t : ℝ) : ℝ := (100 * t + 7) / 14

theorem normalize_left_inverse (t : ℝ) :
    (7 : ℝ) / 100 * (2 * normalize t - 1) = t := by
  unfold normalize
  ring

theorem offset_fits {t : ℝ} (h : |t| ≤ 1441 / 20000) :
    holds (-128, 8320) (normalize t) := by
  obtain ⟨hl, hu⟩ := abs_le.mp h
  norm_num [holds, normalize]
  constructor <;> linarith

noncomputable def normalized (z : Plane) (w : Fin 6 → ℝ) : Common :=
  ⟨normalize z.re, normalize z.im, w⟩

/-- No assumption on the trial sets or the search proof. -/
theorem physical_cover (z : Plane) (w : Fin 6 → ℝ)
    (hz : ‖z‖ ≤ 1441 / 20000) (hw : unitSix w) :
    ∃ i : Fin 55, i.val < 12 ∧ normalized z w ∈ region i :=
  twelve_cover (normalized z w) (offset_fits ((Complex.abs_re_le_norm z).trans hz))
    (offset_fits ((Complex.abs_im_le_norm z).trans hz)) hw

end C13b.LowerRoots

#print axioms C13b.LowerRoots.rows_length
#print axioms C13b.LowerRoots.zone
#print axioms C13b.LowerRoots.halve
#print axioms C13b.LowerRoots.twelve_cover
#print axioms C13b.LowerRoots.normalize_left_inverse
#print axioms C13b.LowerRoots.offset_fits
#print axioms C13b.LowerRoots.physical_cover
