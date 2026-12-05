import Mathlib.Data.Nat.Digits.Lemmas

/-!
# OEIS A253241

Source: https://oeis.org/A253241
Credit: @romechenko

The entry conjectures that the term at index 237 is -1. Thus, starting at the
decimal integer 237, repeatedly adding its base-12 digit reversal never reaches
a base-12 palindrome. The starting value is included as iteration zero. It is
not a palindrome in base 12. The reversal uses ordinary digits without padding.
-/

namespace OMA.S_oeis_a253241

/-- Reverse the base-12 digits of a natural number. -/
def reverseDigits (n : ℕ) : ℕ :=
  Nat.ofDigits 12 (Nat.digits 12 n).reverse

/-- Add a number to its base-12 reversal. -/
def step (n : ℕ) : ℕ := n + reverseDigits n

theorem main : ∀ k : ℕ, step^[k] 237 ≠ reverseDigits (step^[k] 237) := by
  sorry

end OMA.S_oeis_a253241
