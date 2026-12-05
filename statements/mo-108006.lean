import Mathlib

/-!
# Bounds for the first large prime factor in a consecutive product

Source: https://mathoverflow.net/questions/108006
Credit: @marcusbuffett
-/

open Finset

namespace OMA.S_mo_108006

/-- The product of the first `k` integers starting at `m`
has a prime factor exceeding `n`. -/
def HasLargePrime (m n k : ℕ) : Prop :=
  ∃ p : ℕ, p.Prime ∧ n < p ∧ p ∣ ∏ j ∈ range k, (m + j)

/-- Bertrand's postulate bounds the least length in terms of the start.
When the start is `n + 1`, the least length is exactly the gap to the
next prime above `n`. -/
theorem main :
    (∀ m n : ℕ, n < m → ∃ k ≤ m + 1, HasLargePrime m n k ∧
      ∀ j < k, ¬ HasLargePrime m n j) ∧
    (∀ n p : ℕ, 0 < n → p.Prime → n < p → p ≤ 2 * n →
      (∀ q, q.Prime → n < q → p ≤ q) →
        HasLargePrime (n + 1) n (p - n) ∧
          ∀ j < p - n, ¬ HasLargePrime (n + 1) n j) := by
  sorry

end OMA.S_mo_108006
