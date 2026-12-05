import OMAStatements.S_oeis_a348319
import Mathlib

/-!
# Reduction oeis-a348319.R1

A348319 / Simmons' conjecture: for `n > 1` and `k >= 5` the perfect power `n ^ k`
is never a decimal palindrome.

The claim is split into a finite, kernel-verifiable range and the remaining
unbounded range:

* `H1` checks all pairs with `n <= 10` and `k <= 6` (proved by computation in
  `.agent_memory/bot/staged_steps/oeis-a348319.R1.H1.lean`).
* `H2` is the remaining statement, where either `n > 10` or `k > 6`.

The reduction itself is a plain case split on those two alternatives.
-/

open OMA.S_oeis_a348319

namespace OMA.R_oeis_a348319_R1

/-- Finite case: no `n ^ k` with `1 < n <= 10` and `5 <= k <= 6` is a decimal
palindrome. This is a bounded numerical check. -/
def H1 : Prop :=
  ∀ n k : ℕ, 1 < n → 5 ≤ k → n ≤ 10 → k ≤ 6 → ¬ IsDecimalPalindrome (n ^ k)

/-- Remaining case: the same statement for `n > 10` or `k > 6`. -/
def H2 : Prop :=
  ∀ n k : ℕ, 1 < n → 5 ≤ k → (10 < n ∨ 6 < k) → ¬ IsDecimalPalindrome (n ^ k)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a348319.main := by
  intro h1 h2 n k hn hk
  by_cases h : n ≤ 10 ∧ k ≤ 6
  · exact h1 n k hn hk h.1 h.2
  · have h' : 10 < n ∨ 6 < k := by
      by_cases hn10 : n ≤ 10
      · by_cases hk6 : k ≤ 6
        · exact absurd ⟨hn10, hk6⟩ h
        · exact Or.inr (by omega)
      · exact Or.inl (by omega)
    exact h2 n k hn hk h'

end OMA.R_oeis_a348319_R1
