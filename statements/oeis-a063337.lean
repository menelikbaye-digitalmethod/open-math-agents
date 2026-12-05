import Mathlib

/-
# OEIS A063337

Dimension of the space of weight n cuspidal newforms for Gamma_1(64).

Conjecture (Peter Luschny):
`a(n) = 72*n - 155` for `n > 2`.
-/

namespace OMA.S_oeis_a063337

/-- The OEIS terms, with initial values at indices 2 and 3. -/
def a (n : ℕ) : ℤ :=
  if n = 2 then -1 else 72 * n - 155

theorem main : ∀ n : ℕ, n > 2 → a n = 72 * n - 155 := by
  sorry

end OMA.S_oeis_a063337
