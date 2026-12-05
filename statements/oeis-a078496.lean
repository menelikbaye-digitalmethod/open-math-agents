import Mathlib

/-!
# A078496: Smallest prime p such that p > n and 2*n-p is also prime.

Source: https://oeis.org/A078496
Credit: @Need17Bread

The OEIS offset is 4, and its formula gives the least prime satisfying the
displayed conditions for each index n > 3.
-/

namespace OMA.S_oeis_a078496

theorem main :
    ∀ n : ℕ, 3 < n →
      ∃ p : ℕ, Nat.Prime p ∧ n < p ∧ Nat.Prime (2 * n - p) ∧
        ∀ q : ℕ, Nat.Prime q → n < q → Nat.Prime (2 * n - q) → p ≤ q := by
  sorry

end OMA.S_oeis_a078496
