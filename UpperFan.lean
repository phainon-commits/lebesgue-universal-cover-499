import UpperAreaBridge
import UpperAreaProof

/-!
# An area upper bound for a cyclic list of integral half-planes

For every point of the polygon take a local maximum in the cyclic sequence
of normalized evaluations. The adjacent inequalities put the point between
rays through two consecutive intersections. The middle inequality bounds
the radial coordinate. This works even if some of the fan triangles overlap.

The measure step uses C13b.volume_triangle_zero from LebesgueCover.Defs
and finite subadditivity.
-/

open C13b UpperArea MeasureTheory
open scoped ENNReal

namespace UpperPlacement

set_option autoImplicit false
set_option maxHeartbeats 800000

noncomputable def vec (r : UpperArea.Line) : Plane := ⟨r.a, r.b⟩

noncomputable def point (v : UpperArea.Vertex) : Plane :=
  ⟨(v.x : ℝ) / v.z, (v.y : ℝ) / v.z⟩

noncomputable def score (z : Plane) (r : UpperArea.Line) : ℝ := dot2 (vec r) z / r.c

def triangle (u v : UpperArea.Vertex) : Set Plane :=
  convexHull ℝ ({0, point u, point v} : Set Plane)

def fan (s : UpperArea.Window) : List UpperArea.Line → Set Plane
  | [] => ∅
  | r :: rs => triangle (meet s.left s.right) (meet s.right r) ∪ fan (shift s r) rs

theorem term_formula (u v : UpperArea.Vertex) (hu : 0 < u.z) (hv : 0 < v.z) :
    (fanTerm u v : ℝ) = cross2 (point u) (point v) / 2 := by
  have h : 0 < (u.z : ℝ) := by exact_mod_cast hu
  have h' : 0 < (v.z : ℝ) := by exact_mod_cast hv
  simp only [fanTerm, wedge, divisor, cross2_apply, point]
  push_cast
  field_simp [h.ne', h'.ne'] <;> ring

theorem term_pos {u v : UpperArea.Vertex} {c : Int} (h : edgeCheck u v c = true) :
    0 < (fanTerm u v : ℝ) := by
  unfold edgeCheck at h
  obtain ⟨_, _, _, hw, hd, _⟩ := of_decide_eq_true h
  have hwr : 0 < (wedge u v : ℝ) := by exact_mod_cast hw
  have hdr : 0 < (divisor u v : ℝ) := by exact_mod_cast hd
  unfold fanTerm
  push_cast
  exact div_pos hwr hdr

theorem triangle_measure {u v : UpperArea.Vertex} {c : Int} (h : edgeCheck u v c = true) :
    volume (triangle u v) = ENNReal.ofReal (fanTerm u v : ℝ) := by
  have hp := term_pos h
  unfold edgeCheck at h
  obtain ⟨_, hu, hv, _⟩ := of_decide_eq_true h
  rw [term_formula u v hu hv] at hp ⊢
  rw [triangle, volume_triangle_zero, abs_of_pos (show 0 < cross2 (point u) (point v) by
    linarith only [hp])]

theorem accepted_cons {s : UpperArea.Window} {x : UpperArea.Line} {rs : List UpperArea.Line}
    (h : (scan s (x :: rs)).accepted = true) :
    edgeCheck (meet s.left s.right) (meet s.right x) s.right.c = true ∧
    (scan (shift s x) rs).accepted = true := by
  change ((cell s x).accepted && (scan (shift s x) rs).accepted) = true at h
  exact Bool.and_eq_true_iff.mp h

theorem fan_measure (s : UpperArea.Window) (rs : List UpperArea.Line)
    (h : (scan s rs).accepted = true) :
    0 ≤ (fanSum s rs : ℝ) ∧ volume (fan s rs) ≤ ENNReal.ofReal (fanSum s rs : ℝ) := by
  induction rs generalizing s with
  | nil => simp [fan, fanSum]
  | cons x rs ih =>
    obtain ⟨he, ht⟩ := accepted_cons h
    obtain ⟨hn, hm⟩ := ih (shift s x) ht
    have hp := (term_pos he).le
    rw [fan, fanSum, Rat.cast_add]
    refine ⟨add_nonneg hp hn, ?_⟩
    rw [ENNReal.ofReal_add hp hn]
    exact (measure_union_le _ _).trans (add_le_add (triangle_measure he).le hm)

end UpperPlacement

#check UpperPlacement.fan_measure
#print axioms UpperPlacement.term_formula
#print axioms UpperPlacement.fan_measure
