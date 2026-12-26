module

public import LebesgueCover.Hull499Geometry
public import LebesgueCover.FanArea
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Data.List.FinRange

/-!
## Linear and near-linear checks for the exact area of the rational 499-gon
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace C13b

set_option maxHeartbeats 10000000
set_option maxRecDepth 8000

def detGrid499 (a b : Int × Int) : Int := a.1 * b.2 - a.2 * b.1

def areaTerm499 (i : Fin 499) : Int :=
  detGrid499 (gridAt499 i) (gridAt499 (next499 i))

/-- An integer label obtained by rounding the first normalized coordinate down. -/
def normalLabel499 (i : Fin 499) : Int :=
  ((gridAt499 (next499 i)).2 - (gridAt499 i).2) * gridDen499 * gridDen499 / areaTerm499 i

private abbrev onEdges499 (f : (Int × Int) → (Int × Int) → Int) : List Int :=
  List.zipWith f vertices499 shifted499

private lemma onEdges499_eq (f : (Int × Int) → (Int × Int) → Int) :
    onEdges499 f = List.ofFn fun i => f (gridAt499 i) (gridAt499 (next499 i)) := by
  unfold onEdges499
  apply List.ext_getElem
  · rw [List.length_zipWith,vertices499_length,shifted499_length,min_self,List.length_ofFn]
  · intro i _ hiLen
    have hi := hiLen
    rw [List.length_ofFn] at hi
    rw [List.getElem_zipWith,List.getElem_ofFn]
    exact congrArg (f (gridAt499 ⟨i,hi⟩)) (shifted499_at ⟨i,hi⟩)

private def label (x y : Int × Int) :=
  (y.2 - x.2) * gridDen499 * gridDen499 / detGrid499 x y

/-- Structural recursion keeps the permutation check reducible in the kernel.
Even if a limit is too small, it preserves every entry. The subsequent
strict increase check certifies the result actually used. -/
private def mergeSteps : Nat → List Int → List Int → List Int
  | 0, xs, ys => xs ++ ys
  | _ + 1, [], ys => ys
  | _ + 1, x :: xs, [] => x :: xs
  | n + 1, x :: xs, y :: ys =>
    if x ≤ y then x :: mergeSteps n xs (y :: ys)
    else y :: mergeSteps n (x :: xs) ys

private lemma mergeSteps_perm (n : Nat) (xs ys : List Int) :
    (mergeSteps n xs ys).Perm (xs ++ ys) := by
  induction n generalizing xs ys with
  | zero => exact List.Perm.refl _
  | succ n ih =>
    cases xs with
    | nil => simp [mergeSteps]
    | cons x xs =>
      cases ys with
      | nil => simp [mergeSteps]
      | cons y ys =>
        rw [mergeSteps]
        split
        · exact (ih xs (y :: ys)).cons x
        · exact ((ih (x :: xs) ys).cons y).trans List.perm_middle.symm

private def sortSteps : Nat → List Int → List Int
  | 0, xs => xs
  | n + 1, xs =>
    let k := xs.length / 2
    mergeSteps xs.length (sortSteps n (xs.take k)) (sortSteps n (xs.drop k))

private lemma sortSteps_perm (n : Nat) (xs : List Int) : (sortSteps n xs).Perm xs := by
  induction n generalizing xs with
  | zero => exact List.Perm.refl _
  | succ n ih =>
    rw [sortSteps]
    let k := xs.length / 2
    refine (mergeSteps_perm _ _ _).trans ?_
    refine ((ih (xs.take k)).append (ih (xs.drop k))).trans ?_
    rw [List.take_append_drop]

private def incFrom : Int → List Int → Bool
  | _, [] => true
  | a, b :: l => decide (a < b) && incFrom b l

private def increasing : List Int → Bool
  | [] => true
  | a :: l => incFrom a l

private lemma increasing_step (a b : Int) (l : List Int) :
    increasing (a :: b :: l) = (decide (a < b) && increasing (b :: l)) := rfl

private lemma increasing_sound : ∀ l : List Int, increasing l = true → l.Pairwise (· < ·)
  | [], _ => List.Pairwise.nil
  | [_], _ => by simp
  | a :: b :: l, h => by
    rw [increasing_step, Bool.and_eq_true, decide_eq_true_eq] at h
    have ht := increasing_sound (b :: l) h.2
    refine List.pairwise_cons.mpr ⟨?_,ht⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl|hx
    · exact h.1
    · exact h.1.trans ((List.pairwise_cons.mp ht).1 x hx)

private lemma nodup_of_sorted (l : List Int) (h : increasing (sortSteps 9 l) = true) : l.Nodup := by
  have hs := increasing_sound _ h
  apply (sortSteps_perm 9 l).nodup_iff.mp
  exact hs.imp (fun hlt => ne_of_lt hlt)

theorem areaSum499 : (List.ofFn areaTerm499).sum = 1688161979569082894672789 := by
  have h : (onEdges499 detGrid499).sum = 1688161979569082894672789 := by decide +kernel
  rw [onEdges499_eq] at h
  exact h

theorem normalLabels499_nodup : (List.ofFn normalLabel499).Nodup := by
  have h : (onEdges499 label).Nodup := nodup_of_sorted (onEdges499 label) (by decide +kernel)
  rw [onEdges499_eq] at h
  exact h

/-- The sums of the two integer coordinates distinguish the 499 vertices. -/
theorem gridAt499_injective : Function.Injective gridAt499 := by
  have h : (onEdges499 (fun x _ => x.1 + x.2)).Nodup :=
    nodup_of_sorted _ (by decide +kernel)
  rw [onEdges499_eq] at h
  intro i j he
  apply List.nodup_ofFn.mp h
  change (gridAt499 i).1 + (gridAt499 i).2 = (gridAt499 j).1 + (gridAt499 j).2
  rw [he]

theorem vertexAt499_injective : Function.Injective vertexAt499 := by
  intro i j he
  have hg : (gridDen499 : ℝ) ≠ 0 := by norm_num [gridDen499]
  apply gridAt499_injective
  apply Prod.ext
  · have h := congrArg Complex.re he
    change ((gridAt499 i).1 : ℝ) / (gridDen499 : ℝ) =
      ((gridAt499 j).1 : ℝ) / (gridDen499 : ℝ) at h
    exact_mod_cast (div_left_inj' hg).mp h
  · have h := congrArg Complex.im he
    change ((gridAt499 i).2 : ℝ) / (gridDen499 : ℝ) =
      ((gridAt499 j).2 : ℝ) / (gridDen499 : ℝ) at h
    exact_mod_cast (div_left_inj' hg).mp h

lemma exact_det499 (i : Fin 499) :
    cross2 (vertexAt499 i) (vertexAt499 (next499 i)) =
      (areaTerm499 i : ℝ) / ((gridDen499 : ℝ) * (gridDen499 : ℝ)) := by
  simp only [vertexAt499, point499, cross2_apply, areaTerm499, detGrid499, div_mul_div_comm,
    Int.cast_sub, Int.cast_mul, ← sub_div]

noncomputable def normal499 (i : Fin 499) : Plane :=
  fanNormal (vertexAt499 i) (vertexAt499 (next499 i))

lemma normalLabel499_eq (i : Fin 499) :
    ⌊(normal499 i).re * (gridDen499 : ℝ)⌋ = normalLabel499 i := by
  have hg : (0 : ℝ) < (gridDen499 : ℝ) := by norm_num [gridDen499]
  have hd := crossPos499 i
  rw [exact_det499] at hd
  have hdet : (0 : ℝ) < areaTerm499 i :=
    (div_pos_iff_of_pos_right (mul_pos hg hg)).mp hd
  have hz : (0 : ℤ) < areaTerm499 i := by exact_mod_cast hdet
  let t := ((gridAt499 (next499 i)).2 - (gridAt499 i).2) * gridDen499 * gridDen499
  have hr : (normal499 i).re * (gridDen499 : ℝ) = (t : ℝ) / (areaTerm499 i : ℝ) := by
    simp only [normal499, fanNormal, exact_det499]
    simp only [vertexAt499, point499, t, Int.cast_sub, Int.cast_mul]
    field_simp [hdet.ne', hg.ne']
  rw [hr, Int.floor_div_cast_of_nonneg hz.le, Int.floor_intCast]
  rfl

theorem normal499_injective : Function.Injective normal499 := by
  intro i j he
  apply (List.nodup_ofFn.mp normalLabels499_nodup)
  rw [← normalLabel499_eq, ← normalLabel499_eq, he]

end C13b
