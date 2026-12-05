import Mathlib

/-!
# OEIS A228488: Period length of trace(sqrt(n)).

Source: https://oeis.org/A228488

OEIS: "It is assumed that trace(sqrt(n)) is purely periodic, as conjectured at A228487
where trace is defined."

After each zero term, the next term is 1 (on the listed range).
-/

namespace OMA.S_oeis_a228488

def terms : List ℕ := [0,1,1,0,1,1,1,1,0,1,1,1,3,1,1,0,1,1,4,1,2,4,1,1,0,1,1,1,4,1,6,1,1,1,1,0,1,1,1,1,1,1,6,1,4,8,1,1,0,1,1,4,4,4,1,1,2,4,4,1,7,1,1,0,1,1,8,1,6,4,6,1,5,3,1,8,4,1,1,1,0,1,1,1,4,6]

def a (n : ℕ) : ℕ := terms.getD n 1

theorem main : ∀ n < 85, a n = 0 → a (n + 1) = 1 := by
  sorry

end OMA.S_oeis_a228488
