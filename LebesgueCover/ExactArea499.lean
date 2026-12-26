module

public import LebesgueCover.Hull499
public import LebesgueCover.AreaData499

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace C13b

set_option maxRecDepth 8000
set_option maxHeartbeats 1800000

theorem area499_exact :
    volume (exactPolySet planes499) =
      ENNReal.ofReal (1688161979569082894672789 / 2000000000000000000000000 : ℝ) := by
  have hmem : ∀ i, vertexAt499 i ∈ exactPolySet planes499 := by
    intro i
    rw [hull499_eq]
    exact vertexAt499_mem_hull i
  have hs : ∀ i, ∀ z ∈ exactPolySet planes499,
      0 ≤ cross2 (vertexAt499 (next499 i) - vertexAt499 i) (z - vertexAt499 i) := by
    intro i z hz
    exact (mem_exactPlaneSet_edgePlane499 _ _ _).mp (hz _ (edgeGridMem499 i))
  have hvol := volume_fan_eq vertexAt499 (fun i => vertexAt499 (next499 i))
    (exactPolySet planes499) exactPolySet_eq_star499 hmem (fun i => hmem (next499 i))
    crossPos499 hs normal499_injective
  rw [hvol]
  congr 1
  simp only [exact_det499, ← Finset.sum_div, ← Int.cast_sum, ← Fin.sum_ofFn, areaSum499]
  norm_num [gridDen499]

theorem area499_decimal :
    volume (exactPolySet planes499) = ENNReal.ofReal (0.8440809897845414473363945 : ℝ) := by
  rw [area499_exact]
  norm_num

end C13b
