import SignCore

namespace SignCube.Controls

/-- 3 + 2x − 4y + 5xy. The two x-faces have minima 4 and −8. -/
def rows : Terms := [(0,3),(1,2),(2,-4),(3,5)]
def p := rows.map decode
def left := p.map (freeze 1 false)
def right := p.map (freeze 1 true)
def plus : Prices := [(0,0),(0,0),(-4,0),(0,5)]
def minus : Prices := [(0,0),(0,0),(-4,0),(0,-5)]

theorem left_ok : Lower left (-8) := leaf left plus _ (by decide +kernel)
theorem right_ok : Lower right (-8) := leaf right minus _ (by decide +kernel)
theorem minimum : Minimum rows 1 (-8) :=
  attained (fork 1 left_ok right_ok) (by decide +kernel)

theorem exact_left : Lower left 4 := leaf left plus _ (by decide +kernel)
theorem no_shared_higher_goal : verify right minus (-7) = false := by decide +kernel
theorem wrong_witness : polynomial rows (flags 2) ≠ -8 := by decide +kernel
theorem wrong_sign : verify right plus (-8) = false := by decide +kernel
theorem missing_term : verify right minus.tail (-8) = false := by decide +kernel
theorem wrong_split : verify (p.map (freeze 2 false)) plus 4 = false := by decide +kernel
theorem wrong_cost : verify left plus 5 = false := by decide +kernel

#check minimum
#print axioms minimum

end SignCube.Controls
