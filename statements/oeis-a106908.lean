import Mathlib

/-!
# A106908: Primes of the form 4x^2 + 3xy + 4y^2

Source: https://oeis.org/A106908

Primes of the form `4x^2 + 3xy + 4y^2` with integers `x` and `y`. There are infinitely many such
primes.
-/

namespace OMA.S_oeis_a106908

theorem main :
    {p : ℕ | p.Prime ∧ ∃ x y : ℤ, (p : ℤ) = 4 * x ^ 2 + 3 * x * y + 4 * y ^ 2}.Infinite := by
  sorry

end OMA.S_oeis_a106908
