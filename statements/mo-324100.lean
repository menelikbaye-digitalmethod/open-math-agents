import Mathlib

/-!
# Consecutive integers each of which has a large prime factor

Source: https://mathoverflow.net/questions/324100
Credit: @jarrettbranch

The question: *Let P(n) be the greatest prime factor of n. Is it true that for each k ≥ 1 there
exists n ≥ 1 such that P(n + i) > √(n + i) for all i = 1,...,k?* (A second question asks for an
upper bound on the least such `n`; it is not stated here.)

Conventions:
* `P(m)` is the largest element of `m.primeFactors` (`0` for `m ≤ 1`, which does not occur here
  since `n + i ≥ 2`). For natural numbers, `P(m) > √m` iff `P(m)^2 > m`.
* `main` states the affirmative answer.
-/

namespace OMA.S_mo_324100

/-- The greatest prime factor of `m` (`0` if `m` has none). -/
def P (m : ℕ) : ℕ := m.primeFactors.sup id

/-- The question of mo-324100, in the affirmative: for every `k ≥ 1` some `n ≥ 1` has
`P(n+i) > √(n+i)` for `i = 1, ..., k`. -/
theorem main : ∀ k : ℕ, 1 ≤ k → ∃ n : ℕ, 1 ≤ n ∧ ∀ i : ℕ, 1 ≤ i → i ≤ k → n + i < P (n + i) ^ 2 := by
  sorry

end OMA.S_mo_324100
