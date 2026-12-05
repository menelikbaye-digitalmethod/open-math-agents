import Mathlib

/-!
# A353004: Numbers k such that 2*k^2 + 29 is semiprime

Source: https://oeis.org/A353004

Bunyakovsky's conjecture implies there are infinitely many nonnegative integers `k` such that
`2 * k^2 + 29` is semiprime (a product of two primes, not necessarily distinct).
-/

namespace OMA.S_oeis_a353004

theorem main :
    {k : ℕ | ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2 * k ^ 2 + 29 = p * q}.Infinite := by
  sorry

end OMA.S_oeis_a353004
