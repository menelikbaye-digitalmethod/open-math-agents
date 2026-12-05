import Mathlib

/-!
# Which numbers are the sum of two palindromes?
The question asks for a characterization of the positive integers that are a sum of
two (base-10) palindromes, and remarks that it is easy to find numbers that are not.
Formalized here: the finite special case below 300. A natural number n < 300 is
NOT a sum of two base-10 palindromes (0 counts as a palindrome) exactly when
n is one of 21, 32, 43, 54, 65, 76, 87, 98, 201.
This does not address the general characterization asked about in the question.

Source: https://mathoverflow.net/questions/440972
Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.
-/

namespace OMA.S_mo_440972

/-- A natural number is a base-10 palindrome if its digit list reads the same reversed. -/
def IsPal (n : ℕ) : Prop := (Nat.digits 10 n).reverse = Nat.digits 10 n

instance : DecidablePred IsPal := fun n => by unfold IsPal; infer_instance

theorem main : ∀ n : ℕ, n < 300 →
    ((¬ ∃ a b : ℕ, IsPal a ∧ IsPal b ∧ a + b = n) ↔
      n ∈ ({21, 32, 43, 54, 65, 76, 87, 98, 201} : Finset ℕ)) := by sorry

end OMA.S_mo_440972
