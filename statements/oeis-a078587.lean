import Mathlib

/-!
# OEIS A078587

Source: https://oeis.org/A078587
Credit: @JensFred

Starting at index 4, the sequence assigns to n the largest prime p below n
for which 2n - p is prime. The conjecture is that a term exists at every
index in that range. The strict bound on p makes the two primes distinct.
-/

namespace OMA.S_oeis_a078587

/-- At every index of A078587 there is a greatest eligible prime. -/
theorem main :
    ∀ n : ℕ, 4 ≤ n →
      ∃ p : ℕ, p < n ∧ Nat.Prime p ∧ Nat.Prime (2 * n - p) ∧
        ∀ q : ℕ, q < n → Nat.Prime q → Nat.Prime (2 * n - q) → q ≤ p := by
  sorry

end OMA.S_oeis_a078587
