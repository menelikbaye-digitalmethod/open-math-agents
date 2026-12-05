import Mathlib

/-!
# OEIS A306615: 2n - p prime for a prime divisor p of some n^k - 1

Source: https://oeis.org/A306615 (OEIS Foundation, CC BY-SA 4.0).

Entry: Least positive k such that 2n - p is prime where p is some prime divisor
of n^k - 1, or 0 if no such k exists (offset 1; a(1) = a(2) = a(3) = 0).

Conjecture (in the entry): a(n) >= 1 for n >= 4.

Formalization notes:
* a(n) ≥ 1 means some k ≥ 1 and some prime p ∣ n^k - 1 make 2n - p prime.
* For n ≥ 4 and k ≥ 1, n^k - 1 is positive. If p > 2n the natural-number
  difference `2 * n - p` is 0, which is not prime, so only primes p < 2n can
  qualify, as in the entry.
-/

namespace OMA.S_oeis_a306615

/-- For every n ≥ 4 there are k ≥ 1 and a prime p dividing n^k - 1 with 2n - p prime. -/
theorem main :
    ∀ n : ℕ, 4 ≤ n →
      ∃ k p : ℕ, 1 ≤ k ∧ p.Prime ∧ p ∣ n ^ k - 1 ∧ (2 * n - p).Prime := by
  sorry

end OMA.S_oeis_a306615
