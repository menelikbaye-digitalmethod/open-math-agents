import Mathlib

/-!
# OEIS A179108

The entry lists values of `x` at records of the minimum positive distance
`d = y^2 - x^3`, with `y` positive, squarefree and cubefree, and `x` positive
and squarefree. This alternative states the conjectured next terms as a list.
-/

namespace OMA.S_oeis_a179108

def a (n : ℕ) : ℕ :=
  ([2, 46, 109, 5234, 8158, 720114, 28187351, 110781386, 154319269,
    384242766, 390620082, 3790689201, 65589428378, 53197086958290,
    12813608766102800, 810574762403977000, 471477085999389000])[n - 1]?.getD 0

theorem main : a 14 = 53197086958290 ∧
    a 15 = 12813608766102800 ∧
    a 16 = 810574762403977000 ∧
    a 17 = 471477085999389000 := by
  sorry

end OMA.S_oeis_a179108
