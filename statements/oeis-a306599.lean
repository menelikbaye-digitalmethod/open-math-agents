import Mathlib

/-!
# Octal reverse-and-add stopping times

Source: https://oeis.org/A306599 (A. H. M. Smeets, OEIS Foundation, CC BY-SA 4.0).
Credit: @shingokmg

The entry describes reaching a palindrome in "relatively few steps" or never reaching
one. We read this as a uniform bound on the first time a palindrome is reached,
among all initial values for which such a time exists. A palindromic initial value
already qualifies at step zero, as in the record at zero.
-/

namespace OMA.S_oeis_a306599

/-- Add the number obtained by reversing the base-8 digits. -/
def step (n : ℕ) : ℕ :=
  n + Nat.ofDigits 8 (Nat.digits 8 n).reverse

/-- The standard base-8 expansion is unchanged by reversal. -/
def IsOctalPalindrome (n : ℕ) : Prop :=
  (Nat.digits 8 n).reverse = Nat.digits 8 n

theorem main :
    ∃ B : ℕ, ∀ n : ℕ, (∃ t : ℕ, IsOctalPalindrome (step^[t] n)) →
      ∃ t ≤ B, IsOctalPalindrome (step^[t] n) := by
  sorry

end OMA.S_oeis_a306599
