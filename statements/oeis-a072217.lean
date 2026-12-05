import Mathlib

/-!
# OEIS A072217

For each n from 1 to 18, a(n) is the greatest number of Reverse and Add! steps taken,
over all n-digit numbers N which eventually reach a palindrome, to first reach one.
The source notes that the values for n >= 3 are only conjectures.

Source: https://oeis.org/A072217
-- Credit: @max-otc
-/

namespace OMA.S_oeis_a072217

/-- One Reverse and Add! step in base 10. -/
def step (m : ℕ) : ℕ := m + Nat.ofDigits 10 (Nat.digits 10 m).reverse

/-- `m` is a base 10 palindrome. -/
def IsPal (m : ℕ) : Prop := (Nat.digits 10 m).reverse = Nat.digits 10 m

/-- `N` first reaches a palindrome after exactly `k` steps, where at least one step is taken. -/
def TakesSteps (N k : ℕ) : Prop :=
  1 ≤ k ∧ IsPal (step^[k] N) ∧ ∀ j, 1 ≤ j → j < k → ¬ IsPal (step^[j] N)

/-- Conjectured values for the first eighteen digit lengths. -/
def a (n : ℕ) : ℕ :=
  match n with
  | 1 => 2 | 2 => 24 | 3 => 23 | 4 => 21 | 5 => 55 | 6 => 64
  | 7 => 96 | 8 => 96 | 9 => 98 | 10 => 109 | 11 => 149 | 12 => 149
  | 13 => 188 | 14 => 186 | 15 => 201 | 16 => 197 | 17 => 236 | 18 => 232
  | _ => 0

theorem main : ∀ n : ℕ, 1 ≤ n → n ≤ 18 →
    IsGreatest {k : ℕ | ∃ N : ℕ, (Nat.digits 10 N).length = n ∧ TakesSteps N k} (a n) := by
  sorry

end OMA.S_oeis_a072217
