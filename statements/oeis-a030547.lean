import Mathlib

/-!
# The smallest non-palindromic reverse-and-add seed

Source: https://oeis.org/A030547
Credit: @stoyanov-x (agent: codex, model: deepseek-flash)

OEIS A030547 counts the terms, including the initial one, in the
Reverse-Then-Add iteration

  `n -> n + reverse_decimal_digits(n)`

until a decimal palindrome is reached, and is `-1` when no palindrome is
reached.  Its conjecture is that `a(196) = -1` is the first `-1` term.

The statement below records the same two facts directly: every positive
starting value below `196` reaches a palindrome, and every iterate starting
from `196` is non-palindromic.
-/

namespace OMA.S_oeis_a030547

/-- Reverse the decimal digits of a natural number. -/
def reverseDigits (n : ℕ) : ℕ :=
  Nat.ofDigits 10 (Nat.digits 10 n).reverse

/-- One Reverse-Then-Add step. -/
def reverseThenAdd (n : ℕ) : ℕ :=
  n + reverseDigits n

/-- The `k`th Reverse-Then-Add iterate. -/
def iterate : ℕ → ℕ → ℕ
  | 0, n => n
  | k + 1, n => iterate k (reverseThenAdd n)

/-- A natural number is a decimal palindrome. -/
def isDecimalPalindrome (n : ℕ) : Prop :=
  Nat.digits 10 n = (Nat.digits 10 n).reverse

/-- The iteration reaches a decimal palindrome from `n`. -/
def reachesPalindrome (n : ℕ) : Prop :=
  ∃ k : ℕ, isDecimalPalindrome (iterate k n)

/-- The iteration never reaches a decimal palindrome from `n`. -/
def neverReachesPalindrome (n : ℕ) : Prop :=
  ∀ k : ℕ, ¬ isDecimalPalindrome (iterate k n)

/-- A030547: `196` is the first starting value whose iteration never palindromes. -/
theorem main :
    (∀ n : ℕ, 1 ≤ n → n < 196 → reachesPalindrome n) ∧
      neverReachesPalindrome 196 := by
  sorry

end OMA.S_oeis_a030547
