import Mathlib

/-!
# A236375: Positive integers m with 2^(m-1)*phi(m) - 1 prime, where phi(.) is Euler's totient function.

Source: https://oeis.org/A236375
Credit: @chmillera-hub

The entry records that, according to the conjecture in A236374, this sequence should have
infinitely many terms.

The first terms are `3` (since `2 ^ 2 * 2 - 1 = 7`) and `7` (since `2 ^ 6 * 6 - 1 = 383`).
-/

namespace OMA.S_oeis_a236375

/-- There are infinitely many positive integers `m` such that `2 ^ (m - 1) * φ(m) - 1` is
prime. -/
theorem main : {m : ℕ | 0 < m ∧ (2 ^ (m - 1) * Nat.totient m - 1).Prime}.Infinite := by
  sorry

end OMA.S_oeis_a236375
