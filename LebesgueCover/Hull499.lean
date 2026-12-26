module

public import LebesgueCover.Hull499Geometry
public import LebesgueCover.Hull499Vertices

@[expose] public section

namespace C13b

/-- The half-plane and original vertex descriptions determine the same polygon. -/
theorem hull499_eq : exactPolySet planes499 = convexHull ℝ (point499 '' {v | v ∈ vertices499}) := by
  change exactPolySet planes499 = hull499
  apply Set.Subset.antisymm
  · intro p hp
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (exactPolySet_subset_star499 hp)
    exact triangle499_subset_hull i hi
  · apply convexHull_min _ (convex_exactPolySet planes499)
    rintro _ ⟨z, hz, rfl⟩
    exact point499_mem_exactPolySet hz

theorem exactPolySet_eq_star499 : exactPolySet planes499 = ⋃ i : Fin 499, triangle499 i := by
  refine Set.Subset.antisymm exactPolySet_subset_star499 ?_
  intro p hp
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hp
  rw [hull499_eq]
  exact triangle499_subset_hull i hi

end C13b
