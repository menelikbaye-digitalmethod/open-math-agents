import Mathlib

/-!
# A261345: Distinct prime divisors of the numbers k^2 + 1

Source: https://oeis.org/A261345
-- Credit: @julianibarz

Statement:
Conjecture: n/a(n) <= 1.6.

Conventions:
- The OEIS offset is 1 (the offset field is 1,2), so the conjecture ranges
  over all positive natural numbers n.
- a(n) counts distinct primes dividing at least one k^2 + 1 with 1 <= k <= n.
  The union of the finite sets of prime factors counts each prime once.
- The quotient is taken in the rationals, and 1.6 is exactly 8/5.
- The definition extends to n = 0 by the empty union; main uses only n >= 1.
-/

namespace OMA.S_oeis_a261345

def a (n : ℕ) : ℕ :=
  ((Finset.Icc 1 n).biUnion fun k => (k ^ 2 + 1).primeFactors).card

theorem main : ∀ n : ℕ, 1 ≤ n → (n : ℚ) / (a n : ℚ) ≤ (8 / 5 : ℚ) := by
  sorry

end OMA.S_oeis_a261345
