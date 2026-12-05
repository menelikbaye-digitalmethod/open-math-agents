import Mathlib

/-!
# OEIS A273929: Numbers that are congruent to {5, 6, 7} mod 8 and are squarefree

Source: https://oeis.org/A273929

A273929 consists of the squarefree natural numbers congruent to 5, 6, or 7 modulo 8.
A congruent number is a positive integer that is the area of a right-angled triangle
with rational side lengths, and a primitive congruent number (A006991) is a squarefree
congruent number.

Conjecture (known conditional on the Birch and Swinnerton-Dyer conjecture): every term
of A273929 is a primitive congruent number.
-/

namespace OMA.S_oeis_a273929

/-- `n` is a congruent number: a positive integer that is the area of a right-angled
triangle with positive rational side lengths. -/
def IsCongruentNumber (n : ℕ) : Prop :=
  0 < n ∧ ∃ a b c : ℚ, 0 < a ∧ 0 < b ∧ 0 < c ∧ a ^ 2 + b ^ 2 = c ^ 2 ∧ a * b / 2 = (n : ℚ)

/-- `n` is a primitive congruent number (OEIS A006991): a squarefree congruent number. -/
def IsPrimitiveCongruentNumber (n : ℕ) : Prop :=
  Squarefree n ∧ IsCongruentNumber n

/-- `n` is a term of OEIS A273929: squarefree and congruent to 5, 6, or 7 modulo 8. -/
def IsA273929 (n : ℕ) : Prop :=
  Squarefree n ∧ (n % 8 = 5 ∨ n % 8 = 6 ∨ n % 8 = 7)

/-- Conjecture: every squarefree natural number congruent to 5, 6, or 7 modulo 8 is a
primitive congruent number. -/
theorem main : ∀ n : ℕ, IsA273929 n → IsPrimitiveCongruentNumber n := by
  sorry

end OMA.S_oeis_a273929
