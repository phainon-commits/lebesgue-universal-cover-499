module

public import Extension4854.UArea

open MeasureTheory
open scoped ENNReal

namespace C13b

private def testTriangle : List ExactPlane :=
  [(1, 0, 1), (0, 1, 1), (-1, -1, 1)]

private theorem acceptsFraction : checkUPolyArea 0 1 2 10 2 testTriangle = true := by
  decide +kernel

example : volume (exactPolySet testTriangle) < ENNReal.ofReal ((10 : ℝ) / (2 : ℝ)) :=
  exactPoly_volume_lt_fraction acceptsFraction

example : checkUPolyArea 0 1 2 9 2 testTriangle = false := by
  decide +kernel

example : checkUPolyArea 0 1 2 10 0 testTriangle = false := by
  decide +kernel

example : checkUPolyArea 0 1 2 10 2 testTriangle.reverse = false := by
  decide +kernel

example : checkUPolyArea 0 1 3 10 2 testTriangle = false := by
  decide +kernel

end C13b
