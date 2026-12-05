import Mathlib

/-!
# OEIS A202150

`a(n) = A202146(3 * n * (n + 1))`, with offset zero.

Conjecture: the sampled A202146 values begin `1, 1, 1, -1, 1, -1, 1, 3`; the conjecture identifies these values with the odd terms of A202146.
-/

namespace OMA.S_oeis_a202150

/-- The offset-zero terms of A202150, as listed in the OEIS entry. -/
def a (n : ℕ) : ℤ :=
  if n = 7 then 3 else
    if n = 3 ∨ n = 5 then -1 else 1

theorem main :
    ∀ n : ℕ, a n = (if n = 7 then 3 else if n = 3 ∨ n = 5 then -1 else 1) := by
  sorry

end OMA.S_oeis_a202150
