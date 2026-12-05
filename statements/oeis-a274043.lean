import Mathlib

/-!
# OEIS A274043: Congruent number conjecture for squarefree integers congruent to 5, 6, or 7 mod 8

Source: https://oeis.org/A274043

It is known conditionally on the Birch and Swinnerton-Dyer conjecture (by Tunnell's theorem, 1983)
that every squarefree positive integer congruent to 5, 6, or 7 modulo 8 (A273929) is a primitive
congruent number (A006991). Unconditionally, this remains an open conjecture.

A positive integer `n` is a congruent number if it is the area of a right triangle with rational
side lengths `a, b, c > 0`, i.e. `a ^ 2 + b ^ 2 = c ^ 2` and `a * b / 2 = n`. A primitive
congruent number is a squarefree congruent number.
-/

namespace OMA.S_oeis_a274043

/-- A natural number `n` is a congruent number if it is the area of a right-angled triangle with
positive rational side lengths. -/
def IsCongruentNumber (n : ℕ) : Prop :=
  ∃ a b c : ℚ, 0 < a ∧ 0 < b ∧ 0 < c ∧ a ^ 2 + b ^ 2 = c ^ 2 ∧ a * b / 2 = (n : ℚ)

/-- A primitive congruent number (OEIS A006991) is a squarefree congruent number. -/
def IsPrimitiveCongruentNumber (n : ℕ) : Prop :=
  Squarefree n ∧ IsCongruentNumber n

theorem main :
    ∀ n : ℕ, Squarefree n → (n % 8 = 5 ∨ n % 8 = 6 ∨ n % 8 = 7) →
      IsPrimitiveCongruentNumber n := by
  sorry

end OMA.S_oeis_a274043
