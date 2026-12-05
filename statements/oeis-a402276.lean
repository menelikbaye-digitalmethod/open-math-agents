import Mathlib

/-!
# Thirty primes in a later cluster with gaps at most ten

Source: https://oeis.org/A402276
Author: Jwalin Bhatt

The initial cluster ends at 113. A later cluster has at least thirty
members exactly when thirty consecutive primes beyond 113 have all
twenty-nine consecutive gaps at most ten.
-/

namespace OMA.S_oeis_a402276

theorem main : ∃ i : ℕ, 113 < Nat.nth Nat.Prime i ∧
    ∀ j : ℕ, j < 29 → Nat.nth Nat.Prime (i + j + 1) ≤ Nat.nth Nat.Prime (i + j) + 10 := by
  sorry

end OMA.S_oeis_a402276
