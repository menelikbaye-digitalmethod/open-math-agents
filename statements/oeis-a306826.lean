import Mathlib

/-!
# OEIS A306826: a Fermat-congruence recursion that seems to produce only primes

Source: https://oeis.org/A306826 (OEIS Foundation, CC BY-SA 4.0).

Entry: a(0) = 1; a(n) is the smallest integer k > a(n-1) such that
2^(k-1) == 1 (mod a(n-1)*k) (offset 0, data 1, 3, 5, 13, 37, 73, 109, ...).

Conjecture (in the entry): a(n) is prime for every n > 0, namely a(n) is the
smallest odd prime p > a(n-1) such that 2^(p-1) == 1 (mod a(n-1)), with
a(0) = 1.

Formalization notes:
* We state the first form, "a(n) is prime for every n > 0"; the "namely" clause
  is a reformulation of it.
* The smallest such k is `sInf` of the set of admissible k. If no such k
  existed, `sInf` would give 0, which is not prime, so the statement also
  asserts that every term exists.
-/

namespace OMA.S_oeis_a306826

/-- A306826. -/
noncomputable def a : ℕ → ℕ
  | 0 => 1
  | n + 1 => sInf {k : ℕ | a n < k ∧ 2 ^ (k - 1) ≡ 1 [MOD a n * k]}

/-- Every term after the first is prime. -/
theorem main : ∀ n : ℕ, 0 < n → (a n).Prime := by
  sorry

end OMA.S_oeis_a306826
