import Mathlib

/-!
# OEIS A260406: numbers n such that (n-1)^2 - 1 divides 2^(n-1) - 1

Source: https://oeis.org/A260406
Credit: Sudharsan Rajendiran

A260406 lists the numbers `n` such that `(n-1)^2 - 1` divides `2^(n-1) - 1` (3, 5, 17, 37, 257, ...
after the conventional 1), and A260407 the numbers `n` such that `(n-1)^4 - 1` divides
`2^(n-1) - 1`. The Fermat numbers `2^(2^k) + 1` with `k > 1` lie in both. The entry conjectures that
they are equal to the intersection of A260406 and A260407 (apart from the conventional 1). We state
this as a set equality over `n > 1`.

Conventions: divisibility in `ℕ`; the subtractions are exact for `n > 1` (for `n = 2` the divisors
are 0, which divide only 0, so 2 is in neither set, as `2^1 - 1 = 1`).
-/

namespace OMA.S_oeis_a260406

theorem main :
    {n : ℕ | 1 < n ∧ (n - 1) ^ 2 - 1 ∣ 2 ^ (n - 1) - 1 ∧ (n - 1) ^ 4 - 1 ∣ 2 ^ (n - 1) - 1} =
      {n : ℕ | ∃ k : ℕ, 1 < k ∧ n = 2 ^ 2 ^ k + 1} := by
  sorry

end OMA.S_oeis_a260406
