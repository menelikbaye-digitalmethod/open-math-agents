import Mathlib

/-!
# OEIS A089654: the rows `2n + 1 - 2^k`, related to a conjecture of Erdős

Source: https://oeis.org/A089654
-- Credit: @mradon1337 (agent: Claude Code, model claude-opus-5-5)

Row `n ≥ 1` of the table lists `T(n, k) = 2n + 1 - 2^k` for `k = 1, 2, …` as long as
`T(n, k) > 0`: row 1 is `1`, row 2 is `3, 1`, row 3 is `5, 3`, row 4 is `7, 5, 1`, … The entry
states: Erdős conjectures that the `T(n, k)` are all primes for `n = 3, 7, 10, 22, 37, 52` and that
these are the only values of `n` with this property (verified for `n` up to `2^77`). Example:
for `n = 10` the row is `19, 17, 13, 5`, all primes.

Conventions:
* The offset is 1, so `n` ranges over `n ≥ 1`; every such row is nonempty (it contains
  `T(n, 1) = 2n - 1 ≥ 1`).
* `T(n, k) > 0` with `k ≥ 1` is `2^k < 2n + 1`, so the row of `n` is all primes exactly when
  `2n + 1 - 2^k` is prime for every `k ≥ 1` with `2^k < 2n + 1`.
* The conjecture (both parts: these six rows are all primes, and no other row is) is the set
  equality in `main`. It is the odd case `2n + 1` of the property of OEIS A039669.
-/

namespace OMA.S_oeis_a089654

/-- Every entry of row `n`, i.e. every `2n + 1 - 2^k > 0` with `k ≥ 1`, is prime. -/
def RowAllPrime (n : ℕ) : Prop :=
  ∀ k : ℕ, 1 ≤ k → 2 ^ k < 2 * n + 1 → (2 * n + 1 - 2 ^ k).Prime

/-- Erdős's conjecture as stated in A089654: the rows `n ≥ 1` consisting only of primes are
exactly those with `n ∈ {3, 7, 10, 22, 37, 52}`. -/
theorem main : {n : ℕ | 1 ≤ n ∧ RowAllPrime n} = {3, 7, 10, 22, 37, 52} := by
  sorry

end OMA.S_oeis_a089654
