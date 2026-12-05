import Mathlib

/-!
# OEIS A147307: Numbers A of the constrained search for ABC records described in A147306.

Source: https://oeis.org/A147307

OEIS: "The sequences A147305, a(n) and A147307 are steered by searching for records in the ABC conjecture along increasing C confined as described in A147306."
-/

namespace OMA.S_oeis_a147307

/-- Known initial terms of A147307 (offset 1). -/
def a (n : ℕ) : ℕ := [1,1,1,1,1,1,5,19,41,125,23,1,1,1,95].getD (n - 1) 0

theorem main : a 7 = 5 ∧ a 8 = 19 ∧ a 9 = 41 ∧ a 10 = 125 ∧ a 11 = 23 ∧ a 15 = 95 := by
  sorry

end OMA.S_oeis_a147307
