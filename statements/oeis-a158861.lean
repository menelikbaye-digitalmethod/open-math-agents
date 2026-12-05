import Mathlib

/-!
# A158861: the lesser of twin prime pairs with each prime in a different millennium

Source: https://oeis.org/A158861
Credit: @jarrettbranch

A158861 lists the lesser members `p` of twin prime pairs `(p, p + 2)` such that `p` and `p + 2` lie
in different millennia: `2999, 8999, 101999, 164999, ...`. The entry records:
*The sequence is conjecturally infinite.*

Conventions:
* The millennium of a natural number `n` is `n / 1000` (natural division). So `p` and `p + 2` are in
  different millennia when `p / 1000 ≠ (p + 2) / 1000`. This matches the data: `2999 / 1000 = 2`
  and `3001 / 1000 = 3`.
-/

namespace OMA.S_oeis_a158861

/-- The terms of A158861: lesser twin primes `p` with `p` and `p + 2` in different millennia. -/
def terms : Set ℕ := {p | p.Prime ∧ (p + 2).Prime ∧ p / 1000 ≠ (p + 2) / 1000}

/-- OEIS A158861 conjecture: the sequence is infinite. -/
theorem main : terms.Infinite := by
  sorry

end OMA.S_oeis_a158861
