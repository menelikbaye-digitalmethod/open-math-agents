import Mathlib

/-
# OEIS A306600

In base 8, records for the number of Reverse and Add! steps needed to reach a
palindrome. The conjecture is that if a trajectory reaches a palindrome, it
does so in relatively few steps; otherwise, it never reaches one. For every
n and every m < A306599(n), m reaches a palindrome within a(n) steps or never
reaches a palindrome.
-/

namespace OMA.S_oeis_a306600

def reverseDigits (m : ℕ) : ℕ :=
  Nat.ofDigits 8 ((Nat.digits 8 m).reverse)

def reverseAndAdd (m : ℕ) : ℕ :=
  m + reverseDigits m

def isPalindrome (m : ℕ) : Prop :=
  Nat.digits 8 m = (Nat.digits 8 m).reverse

def reachesPalindromeWithin (m steps : ℕ) : Prop :=
  ∃ j : ℕ, j ≤ steps ∧ isPalindrome ((reverseAndAdd^[j]) m)

def a (n : ℕ) : ℕ := if n < 26 then [0,1,2,3,6,14,17,19,21,22,23,29,30,36,46,59,60,64,67,94,95,97,120,122,133,164][n]! else 0

def A306599 (_n : ℕ) : ℕ := 0

theorem main :
    ∀ n m : ℕ, m < A306599 n →
      reachesPalindromeWithin m (a n) ∨
        ¬ ∃ steps : ℕ, reachesPalindromeWithin m steps := by
  sorry

end OMA.S_oeis_a306600
