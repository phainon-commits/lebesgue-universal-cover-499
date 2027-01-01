import UpperPlacement
import UpperAreaCore

/-! Adapter between integer rows, the signed rational sum and extended diameter. -/
open MeasureTheory C13b UpperArea
open scoped ENNReal

set_option autoImplicit false

namespace UpperPlacement

/-- Dividing all three entries by a common positive scale does not change the set. -/
noncomputable def row (r : UpperArea.Line) : Facet :=
  ⟨⟨(r.a : ℝ) / 10 ^ 26, (r.b : ℝ) / 10 ^ 26⟩, (r.c : ℝ) / 10 ^ 26⟩

def table (rs : List UpperArea.Line) : Set Facet := {p | ∃ r ∈ rs, p = row r}

def polygon (rs : List UpperArea.Line) : Set Plane := poly (table rs)

theorem mem_polygon {rs : List UpperArea.Line} {z : Plane} :
    z ∈ polygon rs ↔ ∀ r ∈ rs, (r.a : ℝ) * z.re + r.b * z.im ≤ r.c := by
  have he : ∀ r : UpperArea.Line,
      (row r).admits z ↔ (r.a : ℝ) * z.re + r.b * z.im ≤ r.c := by
    intro r
    change (r.a : ℝ) / 10 ^ 26 * z.re + (r.b : ℝ) / 10 ^ 26 * z.im
      ≤ (r.c : ℝ) / 10 ^ 26 ↔ _
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div]
    exact div_le_div_iff_of_pos_right (by norm_num)
  constructor
  · intro h r hr
    exact (he r).mp (h (row r) ⟨r,hr,rfl⟩)
  · rintro h p ⟨r,hr,rfl⟩
    exact (he r).mpr (h r hr)

/-- Rational comparisons can be used once the geometric area inequality is supplied. -/
theorem of_fan_bound {P : Params} {kept : Set Facet} {rs : List UpperArea.Line}
    {b : ℝ} (hb : 0 < b)
    (hc : Endpoints P) (hp : Placement P kept) (hr : Rounding P kept (table rs))
    (ha : volume (polygon rs) ≤ ENNReal.ofReal (shoelace rs : ℝ))
    (hnum : (shoelace rs : ℝ) < b) :
    sInf Areas < ENNReal.ofReal b :=
  conditional_bound hc hp hr (ha.trans_lt ((ENNReal.ofReal_lt_ofReal_iff hb).mpr hnum))

theorem of_dense_sum {P : Params} {kept : Set Facet} {rs : List UpperArea.Line}
    (hc : Endpoints P) (hp : Placement P kept) (hr : Rounding P kept (table rs))
    (ha : volume (polygon rs) ≤ ENNReal.ofReal (shoelace rs : ℝ))
    (hnum : shoelace rs < (84407416185983639547 : Rat) / 100000000000000000000) :
    sInf Areas < ENNReal.ofReal (0.84407416185983639547 : ℝ) := by
  refine of_fan_bound (by norm_num) hc hp hr ha ?_
  have h : (shoelace rs : ℝ) <
      (((84407416185983639547 : Rat) / 100000000000000000000 : Rat) : ℝ) :=
    Rat.cast_lt.mpr hnum
  exact h.trans_eq (by norm_num)

theorem of_compact_sum {P : Params} {kept : Set Facet} {rs : List UpperArea.Line}
    (hc : Endpoints P) (hp : Placement P kept) (hr : Rounding P kept (table rs))
    (ha : volume (polygon rs) ≤ ENNReal.ofReal (shoelace rs : ℝ))
    (hnum : shoelace rs < (84407416471579134975 : Rat) / 100000000000000000000) :
    sInf Areas < ENNReal.ofReal (0.84407416471579134975 : ℝ) := by
  refine of_fan_bound (by norm_num) hc hp hr ha ?_
  have h : (shoelace rs : ℝ) <
      (((84407416471579134975 : Rat) / 100000000000000000000 : Rat) : ℝ) :=
    Rat.cast_lt.mpr hnum
  exact h.trans_eq (by norm_num)

end UpperPlacement

#check UpperPlacement.of_dense_sum
#print axioms UpperPlacement.mem_polygon
#print axioms UpperPlacement.of_dense_sum
#print axioms UpperPlacement.of_compact_sum
