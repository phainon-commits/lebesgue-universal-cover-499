module

public import LebesgueCover.Hull499VertexCore

@[expose] public section

namespace C13b

open Hull499VertexCert

private theorem blocks_checked : blocks.all validBlock = true := by decide +kernel

private theorem part0Checked : Planes499Data.part0.all checkEdge = true := by decide +kernel
private theorem part1Checked : Planes499Data.part1.all checkEdge = true := by decide +kernel
private theorem part2Checked : Planes499Data.part2.all checkEdge = true := by decide +kernel
private theorem part3Checked : Planes499Data.part3.all checkEdge = true := by decide +kernel
private theorem part4Checked : Planes499Data.part4.all checkEdge = true := by decide +kernel
private theorem part5Checked : Planes499Data.part5.all checkEdge = true := by decide +kernel
private theorem part6Checked : Planes499Data.part6.all checkEdge = true := by decide +kernel
private theorem part7Checked : Planes499Data.part7.all checkEdge = true := by decide +kernel
private theorem part8Checked : Planes499Data.part8.all checkEdge = true := by decide +kernel
private theorem part9Checked : Planes499Data.part9.all checkEdge = true := by decide +kernel

/-- Every rational source vertex satisfies all of the actual polygon's half-planes. -/
theorem point499_mem_exactPolySet {v : Int × Int} (hv : v ∈ vertices499) :
    point499 v ∈ exactPolySet planes499 := by
  have h : planes499.all checkEdge = true := by
    unfold planes499
    simp only [List.all_flatten, List.all_cons, List.all_nil,
      part0Checked, part1Checked, part2Checked, part3Checked, part4Checked,
      part5Checked, part6Checked, part7Checked, part8Checked, part9Checked, Bool.and_true]
  intro p hp
  exact checkEdge_sound blocks_checked (List.all_eq_true.mp h p hp) hv

end C13b
