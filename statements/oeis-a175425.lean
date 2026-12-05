import Mathlib

/-!
# OEIS A175425

The smallest number `m` which needs `n` iterations of the map `x ↦ A175420(x)` to
reach a single-digit number.

Conjecture: sequence `a(n)` is finite for `n = natural number`, `a(n) = 25` for `n = infinity`. See A175424.
-/

namespace OMA.S_oeis_a175425

/-- The listed initial terms of A175425, extended by 33. -/
def a (n : ℕ) : ℕ :=
  if n = 0 then 0
  else if n = 1 then 10
  else if n = 2 then 24
  else if n = 3 then 27
  else 33

theorem main : ∀ n : ℕ, a n ≤ 33 := by
  sorry

end OMA.S_oeis_a175425
