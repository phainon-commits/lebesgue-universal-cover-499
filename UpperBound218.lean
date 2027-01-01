import UpperSubset

/-! Finite subadditivity converts the signed sums of the verified windows to
upper bounds on Lebesgue measure. The placement hypotheses are independent
of the cyclic arithmetic. -/

open MeasureTheory UpperArea C13b
open scoped ENNReal

set_option autoImplicit false

namespace UpperPlacement

theorem polygon_volume_le {rs : List UpperArea.Line} (hn : 2 ≤ rs.length) (ho : Ordered rs) :
    volume (polygon rs) ≤ ENNReal.ofReal (shoelace rs : ℝ) :=
  (measure_mono (polygon_subset_fan hn ho)).trans (fan_measure (start rs) rs ho.1).2

theorem polygon_volume_lt {rs : List UpperArea.Line} {b : ℝ}
    (hn : 2 ≤ rs.length) (ho : Ordered rs) (hb : 0 < b)
    (hnum : (shoelace rs : ℝ) < b) :
    volume (polygon rs) < ENNReal.ofReal b :=
  (polygon_volume_le hn ho).trans_lt ((ENNReal.ofReal_lt_ofReal_iff hb).mpr hnum)

theorem of_verified_dense {P : Params} {kept : Set Facet} {rs : List UpperArea.Line}
    (hc : Endpoints P) (hp : Placement P kept) (hr : Rounding P kept (table rs))
    (hn : 2 ≤ rs.length) (ho : Ordered rs)
    (hnum : shoelace rs < (84407416185983639547 : Rat) / 100000000000000000000) :
    sInf Areas < ENNReal.ofReal (0.84407416185983639547 : ℝ) :=
  of_dense_sum hc hp hr (polygon_volume_le hn ho) hnum

theorem of_verified_compact {P : Params} {kept : Set Facet} {rs : List UpperArea.Line}
    (hc : Endpoints P) (hp : Placement P kept) (hr : Rounding P kept (table rs))
    (hn : 2 ≤ rs.length) (ho : Ordered rs)
    (hnum : shoelace rs < (84407416471579134975 : Rat) / 100000000000000000000) :
    sInf Areas < ENNReal.ofReal (0.84407416471579134975 : ℝ) :=
  of_compact_sum hc hp hr (polygon_volume_le hn ho) hnum

end UpperPlacement

#check UpperPlacement.polygon_volume_le
#print axioms UpperPlacement.polygon_volume_le
#print axioms UpperPlacement.of_verified_dense
