import Mathlib

/-!
# Odious twin locations and the nested recurrence A003160

Source: https://mathoverflow.net/questions/423016
Credit: @marcusbuffett

A positive integer n occurs in the proposed sequence c exactly when 6n+1 and 6n+2
both have odd binary digit sum. It occurs in A095775 exactly when d(2n) = n.
The conjecture equates these membership tests for the sequence d given by the nested
recurrence. The index zero is padded with zero.
-/

namespace OMA.S_mo_423016

/-- A number is odious when its binary digit sum is odd. -/
def odious (n : ℕ) : Prop := (Nat.digits 2 n).sum % 2 = 1

theorem main : ∃ d : ℕ → ℕ,
    d 0 = 0 ∧ d 1 = 1 ∧ d 2 = 1 ∧
    (∀ n : ℕ, 3 ≤ n → d n + d (d (n - 1)) + d (d (n - 2)) = n) ∧
    ∀ n : ℕ, 0 < n → (odious (6 * n + 1) ∧ odious (6 * n + 2) ↔ d (2 * n) = n) := by
  sorry

end OMA.S_mo_423016
