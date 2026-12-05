import Mathlib

/-!
# Consecutive integers with no large prime factors

Source: https://mathoverflow.net/questions/103885
Credit: @futurum-dev

For arbitrarily large positive k, suppose A has no prime factor larger than 2^k
and lies between constant positive multiples of exp(2^k). For every integer
0 < y₀ < A, must there be an integer 0 ≤ s < 2^k such that the product of the
k consecutive integers y₀ + A s + 1 through y₀ + A s + k also has no prime factor
larger than 2^k? The author clarifies that the two comparison constants can differ.

`main` states the negative answer, even when the assertion is required only for
sufficiently large k. Mathlib's smoothness cutoff is strict, hence the +1.
-/

namespace OMA.S_mo_103885

theorem main :
    ¬ ∀ c C : ℝ, 0 < c → c ≤ C → ∃ K : ℕ, ∀ k : ℕ, K ≤ k → 0 < k →
      ∀ A : ℕ, 0 < A → c * Real.exp (2 ^ k) ≤ (A : ℝ) →
        (A : ℝ) ≤ C * Real.exp (2 ^ k) → A ∈ Nat.smoothNumbers (2 ^ k + 1) →
      ∀ y₀ : ℕ, 0 < y₀ → y₀ < A → ∃ s : ℕ, s < 2 ^ k ∧
        (∏ j ∈ Finset.range k, (y₀ + A * s + (j+1))) ∈ Nat.smoothNumbers (2 ^ k + 1) := by
  sorry

end OMA.S_mo_103885
