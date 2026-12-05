import Mathlib

/-!
# A205494: Conjectured row or column n=4 of array A205497.

Source: https://oeis.org/A205494

Formalizes the listed initial terms only. The OEIS definition and conjecture text were not supplied, so this is a data fit, not the conjecture.

Conventions: offset 0.
-/

namespace OMA.S_oeis_a205494

/-- Listed initial terms of A205494, offset 0. -/
def terms : List ℕ :=
  [1, 26, 334, 2951, 20641, 123216, 656683, 3217526, 14786816, 64657546,
   271838823, 1107586989, 4399926007, 17122243560, 65514790830, 247212893755,
   922136438698, 3406871213836, 12486569116765, 45459575562313, 16457810085983]

/-- Term a(n), read from the listed terms. -/
def a (n : ℕ) : ℕ := terms.getD n 0

/-- The first 21 listed terms. -/
theorem main : (List.range 21).map a = terms := by
  sorry

end OMA.S_oeis_a205494
