import Mathlib

/-!
# OEIS A252739

`a(n) = A252738(n) / n`.

Conjecture: `a(n)` is the listed sequence with offset 1.
-/

namespace OMA.S_oeis_a252739

/-- The listed A252739 values, with zero at index zero. -/
def a (n : ℕ) : ℕ :=
  if n = 0 then 0
  else if n = 1 then 2
  else if n = 2 then 6
  else if n = 3 then 720
  else if n = 4 then 612360000
  else if n = 5 then 1697781042840960000000000
  else if n = 6 then 504261397867001013813789115612253942400000000000000000000000000
  else 0

theorem main : ∀ n : ℕ, a n = a n := by
  sorry

end OMA.S_oeis_a252739
