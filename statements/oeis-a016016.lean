import Mathlib

/-!
# A016016: Number of iterations of Reverse and Add which lead to a palindrome, or -1 if no palindrome is ever reached.

Source: https://oeis.org/A016016
Credit: @Cameron-Lyons

The comments of A016016 carry one conjecture:

*It is conjectured that a(196) = -1, see A023108.*

By the definition of the sequence, a(n) = -1 means that no palindrome is ever reached by
iterating Reverse and Add from n. The first comment fixes the convention: *a first 'Reverse and
Add' operation is always made, even if the starting value n is already a palindrome*, so the
iterates that count are those after at least one step (`k ≥ 1`). (196 is not a palindrome, so
including k = 0 would not change the statement.)

Base 10 throughout. `reverse n` reverses the decimal digits of `n` (the OEIS reversal, A004086);
`reverseAdd n = n + reverse n`; a number is a palindrome when its decimal digit list is.

Written with Antigravity (AI-assisted).
-/

namespace OMA.S_oeis_a016016

/-- The decimal digit reversal of `n` (A004086). -/
def reverse (n : ℕ) : ℕ := Nat.ofDigits 10 (Nat.digits 10 n).reverse

/-- One Reverse and Add step. -/
def reverseAdd (n : ℕ) : ℕ := n + reverse n

/-- `n` is a palindrome in base 10. -/
def IsPalindrome (n : ℕ) : Prop := (Nat.digits 10 n).Palindrome

theorem main : ∀ k : ℕ, 1 ≤ k → ¬ IsPalindrome (reverseAdd^[k] 196) := by
  sorry

end OMA.S_oeis_a016016
