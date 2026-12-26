module

public import LebesgueCover.Poly499

@[expose] public section

namespace C13b.Hull499VertexCert

abbrev HomPoint := Int × Int × Int

def homPoint (v : Int × Int) : HomPoint := (v.1, v.2, 1)

def orient (a b c : HomPoint) : Int :=
  a.1 * (b.2.1 * c.2.2 - b.2.2 * c.2.1) -
  a.2.1 * (b.1 * c.2.2 - b.2.2 * c.1) +
  a.2.2 * (b.1 * c.2.1 - b.2.1 * c.1)

def slack (p : ExactPlane) (v : HomPoint) : Int :=
  p.2.2 * v.2.2 - p.1 * v.1 - p.2.1 * v.2.1

structure Block where
  points : List (Int × Int)
  first : HomPoint
  apex : HomPoint
  last : HomPoint

def makeBlock (points : List (Int × Int)) (apex : HomPoint) : Block :=
  ⟨points, homPoint (points.headD (0, 0)), apex, homPoint (points.getLastD (0, 0))⟩

/-- The apex is the reduced homogeneous intersection of the block's first and last edges. -/
def blocks : List Block := [
  makeBlock Vertices499Data.part0 (-1126683321478839917201097279, -4353357909007154328031230832, 2258111694031627),
  makeBlock Vertices499Data.part1 (78880580922576905735556711096, 22230930304209666859791209598, 115848897004630981),
  makeBlock Vertices499Data.part2 (28120418028712085154069573, 120316882303738179626687372, 236627676376279),
  makeBlock Vertices499Data.part3 (463259360967756196474653040, 2612408676531854313803923003, 5002544907134353),
  makeBlock Vertices499Data.part4 (660666755720520180514705446, 5362364776055234076699651746, 10019352398777547),
  makeBlock Vertices499Data.part5 (21575795552510041997257494, 303519920191737661640782255, 554491741595399),
  makeBlock Vertices499Data.part6 (18969894899169766298141785, 22345792704588707301236319960, 39666048312079148),
  makeBlock Vertices499Data.part7 (-151715445709416476690867969, 1459135734742928897782904816, 2694958173896363),
  makeBlock Vertices499Data.part8 (-1156138282233252029022409039, 6781321362913595996100343935, 12922242210817402),
  makeBlock Vertices499Data.part9 (-35789990736412904864882965470958, 21623302092415861446699881103355, 71579981472830444017)
]

def validBlock (b : Block) : Bool :=
  decide (0 < b.apex.2.2 ∧ 0 < orient b.first b.apex b.last) &&
    b.points.all fun v =>
      decide (0 ≤ orient (homPoint v) b.apex b.last ∧
        0 ≤ orient b.first (homPoint v) b.last ∧ 0 ≤ orient b.first b.apex (homPoint v))

def checkBlock (p : ExactPlane) (b : Block) : Bool :=
  decide (0 ≤ slack p b.first ∧ 0 ≤ slack p b.apex ∧ 0 ≤ slack p b.last) ||
    b.points.all (fun v => decide (0 ≤ slack p (homPoint v)))

private theorem slack_orient (p : ExactPlane) (a b c v : HomPoint) :
    orient a b c * slack p v = orient v b c * slack p a +
      orient a v c * slack p b + orient a b v * slack p c := by
  unfold orient slack
  ring

private theorem checkBlock_sound {p : ExactPlane} {b : Block} {v : Int × Int}
    (hb : validBlock b = true) (hp : checkBlock p b = true) (hv : v ∈ b.points) :
    0 ≤ slack p (homPoint v) := by
  rw [checkBlock, Bool.or_eq_true_iff] at hp
  rcases hp with hp | hp
  · have hps : 0 ≤ slack p b.first ∧ 0 ≤ slack p b.apex ∧ 0 ≤ slack p b.last :=
      of_decide_eq_true hp
    rw [validBlock, Bool.and_eq_true] at hb
    have hpos : 0 < orient b.first b.apex b.last :=
      (of_decide_eq_true hb.1 : 0 < b.apex.2.2 ∧ 0 < orient b.first b.apex b.last).2
    have hvs : 0 ≤ orient (homPoint v) b.apex b.last ∧
        0 ≤ orient b.first (homPoint v) b.last ∧ 0 ≤ orient b.first b.apex (homPoint v) :=
      of_decide_eq_true (List.all_eq_true.mp hb.2 v hv)
    refine nonneg_of_mul_nonneg_right ?_ hpos
    rw [slack_orient]
    exact add_nonneg (add_nonneg (mul_nonneg hvs.1 hps.1) (mul_nonneg hvs.2.1 hps.2.1))
      (mul_nonneg hvs.2.2 hps.2.2)
  · exact of_decide_eq_true (List.all_eq_true.mp hp v hv)

private theorem blocks_points : (blocks.map Block.points).flatten = vertices499 := rfl

def checkEdge (p : ExactPlane) : Bool :=
  let scale := gridDen499 * planeScale499
  let a := p.1 / scale
  let b := p.2.1 / scale
  let c := p.2.2 / planeScale499
  decide (p.1 = a * scale ∧ p.2.1 = b * scale ∧ p.2.2 = c * planeScale499) &&
    blocks.all (checkBlock (a, b, c))

theorem checkEdge_sound {p : ExactPlane} {v : Int × Int}
    (hvalid : blocks.all validBlock = true) (hp : checkEdge p = true) (hv : v ∈ vertices499) :
    point499 v ∈ exactPlaneSet p := by
  let scale := gridDen499 * planeScale499
  let a := p.1 / scale
  let b := p.2.1 / scale
  let c := p.2.2 / planeScale499
  have hs : 0 ≤ scale := by norm_num [scale, gridDen499, planeScale499]
  have hg : (0 : ℝ) < (gridDen499 : ℝ) := by norm_num [gridDen499]
  rw [checkEdge, Bool.and_eq_true] at hp
  obtain ⟨hpc, hcheck⟩ := hp
  have hpc' : p.1 = a * scale ∧ p.2.1 = b * scale ∧ p.2.2 = c * planeScale499 :=
    of_decide_eq_true hpc
  rw [← blocks_points] at hv
  obtain ⟨points, hpoints, hv⟩ := List.mem_flatten.mp hv
  obtain ⟨block, hb, rfl⟩ := List.mem_map.mp hpoints
  have hslack : 0 ≤ slack (a, b, c) (homPoint v) := checkBlock_sound
    (List.all_eq_true.mp hvalid block hb) (List.all_eq_true.mp hcheck block hb) hv
  have hv' : a * v.1 + b * v.2 ≤ c := by
    change 0 ≤ c * 1 - a * v.1 - b * v.2 at hslack
    omega
  have hgrid : p.1 * v.1 + p.2.1 * v.2 ≤ p.2.2 * gridDen499 := calc
    p.1 * v.1 + p.2.1 * v.2 = scale * (a * v.1 + b * v.2) := by
      rw [hpc'.1, hpc'.2.1]
      ring
    _ ≤ scale * c := mul_le_mul_of_nonneg_left hv' hs
    _ = p.2.2 * gridDen499 := by rw [hpc'.2.2]; unfold scale; ring
  have hr : (p.1 : ℝ) * (v.1 : ℝ) + (p.2.1 : ℝ) * (v.2 : ℝ) ≤
      (p.2.2 : ℝ) * (gridDen499 : ℝ) := by exact_mod_cast hgrid
  have hdot : dot2 (planeVec p) (point499 v) =
      ((p.1 : ℝ) * (v.1 : ℝ) + (p.2.1 : ℝ) * (v.2 : ℝ)) /
        ((ONE : ℝ) * (gridDen499 : ℝ)) := by
    simp only [planeVec, point499, dot2_apply, div_mul_div_comm, ← add_div]
  have hoff : planeOff p = (p.2.2 : ℝ) * (gridDen499 : ℝ) /
      ((ONE : ℝ) * (gridDen499 : ℝ)) := by
    unfold planeOff
    field_simp [one_pos_R.ne', hg.ne']
  change dot2 (planeVec p) (point499 v) ≤ planeOff p
  rw [hdot, hoff]
  exact div_le_div_of_nonneg_right hr (mul_pos one_pos_R hg).le

end C13b.Hull499VertexCert
