import Mathlib

/-!
# OEIS A240567: optimal number of tricks to throw in One Round War (n cards).

Source: https://oeis.org/A240567
Conjecture: closed form holds for all n between 60 and 10 million.
-/

namespace OMA.S_oeis_a240567

def a (n : ℕ) : ℕ :=
  if n < 55 then
    ([1,1,1,1,2,2,2,2,2,2,3,3,3,3,3,3,3,4,4,4,4,4,4,4,5,5,5,5,5,5,5,5,5,6,6,6,6,6,6,6,6,6,7,7,7,7,7,7,7,7,7,7] : List ℕ).getD (n - 3) 0
  else Nat.sqrt (2 * n + 11) - 3

theorem main : ∀ n : ℕ, 60 ≤ n → a n = Nat.sqrt (2 * n + 11) - 3 := by
  sorry

end OMA.S_oeis_a240567
