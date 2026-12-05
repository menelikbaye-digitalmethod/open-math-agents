import Mathlib

/-!
# A158277: the lesser of twin prime pairs with each prime in a different century

Source: https://oeis.org/A158277
Credit: @jarrettbranch

A158277 lists the lesser members `p` of twin prime pairs `(p, p + 2)` such that `p` and `p + 2` lie
in different centuries: `599, 2999, 3299, 4799, 5099, ...`. The entry records:
*The sequence is conjecturally infinite.*

Conventions:
* The century of a natural number `n` is `n / 100` (natural division). So `p` and `p + 2` are in
  different centuries when `p / 100 ≠ (p + 2) / 100`. This matches the data: `599 / 100 = 5` and
  `601 / 100 = 6`.
-/

namespace OMA.S_oeis_a158277

/-- The terms of A158277: lesser twin primes `p` with `p` and `p + 2` in different centuries. -/
def terms : Set ℕ := {p | p.Prime ∧ (p + 2).Prime ∧ p / 100 ≠ (p + 2) / 100}

/-- OEIS A158277 conjecture: the sequence is infinite. -/
theorem main : terms.Infinite := by
  sorry

end OMA.S_oeis_a158277
