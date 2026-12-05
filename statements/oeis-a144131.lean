import Mathlib

/-!
# A144131: Primes of the form T_4(n) = 8n^4 - 8n^2 + 1

Source: https://oeis.org/A144131

Primes of the form `T_4(n)`, where `T_4(x) = 8x^4 - 8x^2 + 1` is the fourth Chebyshev polynomial
of the first kind. Under Bunyakovsky's conjecture, there are infinitely many such primes.
-/

namespace OMA.S_oeis_a144131

theorem main :
    {p : ℕ | p.Prime ∧ ∃ n : ℕ, (p : ℤ) = 8 * (n : ℤ) ^ 4 - 8 * (n : ℤ) ^ 2 + 1}.Infinite := by
  sorry

end OMA.S_oeis_a144131
