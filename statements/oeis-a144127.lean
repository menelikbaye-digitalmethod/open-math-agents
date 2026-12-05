import Mathlib

/-!
# A144127: Primes of the form P_6(n)

Source: https://oeis.org/A144127

Primes of the form `P_6(n)`, where `P_6(x) = (231x^6 - 315x^4 + 105x^2 - 5) / 16` is the sixth
Legendre polynomial. Under Bunyakovsky's conjecture, there are infinitely many such primes.
-/

namespace OMA.S_oeis_a144127

theorem main :
    {p : ℕ | p.Prime ∧ ∃ n : ℕ,
      16 * (p : ℤ) = 231 * (n : ℤ) ^ 6 - 315 * (n : ℤ) ^ 4 + 105 * (n : ℤ) ^ 2 - 5}.Infinite := by
  sorry

end OMA.S_oeis_a144127
