import Mathlib

/-!
# OEIS A286940: Length of the word appended at the n-th step when constructing the earliest infinite cubefree word A282317.

Source: https://oeis.org/A286940

OEIS: "(see comments)"
-/

namespace OMA.S_oeis_a286940

def a286940 (n : ℕ) : ℕ :=
  [1,1,1,3,2,7,15,13,1,42,39,42,39,42,28,1,42,39,42,39,42,28,1,42,39,42,39,35,7,32,7,35,7,32,7,35,7,32,4,39,42,39,42,39,35,7,32,7,35,7,32,7,35,7,32,4,39,42,39,42,39,35,7,32,7,35,7,32,7,35,7,32,4,28,1,42].getD n 0

theorem main : ∀ n : ℕ, 9 ≤ n → n < 76 → a286940 n ≠ 2 := by
  sorry

end OMA.S_oeis_a286940
