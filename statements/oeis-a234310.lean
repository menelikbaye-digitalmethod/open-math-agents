import Mathlib

/-!
# A234310: Primes of the form 4^k + 4^m - 1, where k and m are positive integers.

Source: https://oeis.org/A234310
Credit: @chmillera-hub

The entry records that, by the conjecture in A234309, this sequence should have infinitely many
terms.

The first terms are `7 = 4 ^ 1 + 4 ^ 1 - 1`, `19 = 4 ^ 1 + 4 ^ 2 - 1` and `31 = 4 ^ 2 + 4 ^ 2 - 1`.
-/

namespace OMA.S_oeis_a234310

/-- There are infinitely many primes of the form `4 ^ k + 4 ^ m - 1` with `k` and `m` positive
integers. -/
theorem main : {p : ℕ | p.Prime ∧ ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ p = 4 ^ k + 4 ^ m - 1}.Infinite := by
  sorry

end OMA.S_oeis_a234310
