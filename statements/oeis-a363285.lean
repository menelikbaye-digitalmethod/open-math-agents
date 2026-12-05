import Mathlib

/-!
# OEIS A363285: for every n some multiple k of 2^n has |sigma(k) - 2k| = 2^n

Source: https://oeis.org/A363285 (OEIS Foundation, CC BY-SA 4.0).

Entry: a(n) is the smallest multiple k of 2^n such that |sigma(k) - 2*k| = 2^n, where sigma is
the sum of divisors A000203 (offset 0, data 1, 10, 12, 56, 752, 992, ...).

Conjecture (from the entry): this sequence is infinite, that is, a(n) exists for every n ≥ 0.

Formalization notes:
* k ranges over positive multiples of 2^n; the absolute difference is taken in ℤ.
* The sequence has offset 0, and a(0) = 1 since |sigma(1) - 2| = 1.
-/

namespace OMA.S_oeis_a363285

open ArithmeticFunction

/-- For every n there is a positive multiple k of 2^n with |sigma(k) - 2k| = 2^n. -/
theorem main : ∀ n : ℕ, ∃ k : ℕ, 0 < k ∧ 2 ^ n ∣ k ∧
    |((sigma 1 k : ℕ) : ℤ) - 2 * k| = 2 ^ n := by
  sorry

end OMA.S_oeis_a363285
