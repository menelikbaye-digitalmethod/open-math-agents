import Mathlib

/-!
# Quaternary quadratic forms whose represented numbers are closed under multiplication

Source: https://mathoverflow.net/questions/89054
Credit: @zarnab222-dev

The question asks when the set of numbers integrally represented by a quaternary form
f(x, y) + B g(z, w) is completely multiplicative (closed under products). It asserts:
(1) this holds for h = x^2 + A y^2 + B z^2 + A B w^2 (a quaternion norm form);
(2) it fails for 3 x^2 + 7 y^2 + 3 z^2 + 7 w^2, which represents 3 and 7 but not 21;
(3) it fails for the repeated binary form 3 x^2 + x y + 3 y^2 (that is,
3 x^2 + x y + 3 y^2 + 3 z^2 + z w + 3 w^2), which represents 3 and 7 but not 21.
This states all three. Represented means: equal to the form at some integers x, y, z, w.
Claim (1) is stated for all integers A and B (the question has positive A and B).
-/

namespace OMA.S_mo_89054

/-- n is represented by x^2 + A y^2 + B z^2 + A B w^2 over the integers. -/
def RepQ (A B n : ℤ) : Prop := ∃ x y z w : ℤ, x ^ 2 + A * y ^ 2 + B * z ^ 2 + A * B * w ^ 2 = n

/-- n is represented by 3 x^2 + 7 y^2 + 3 z^2 + 7 w^2 over the integers. -/
def Rep37 (n : ℤ) : Prop := ∃ x y z w : ℤ, 3 * x ^ 2 + 7 * y ^ 2 + 3 * z ^ 2 + 7 * w ^ 2 = n

/-- n is represented by 3 x^2 + x y + 3 y^2 + 3 z^2 + z w + 3 w^2 over the integers. -/
def Rep313 (n : ℤ) : Prop :=
  ∃ x y z w : ℤ, 3 * x ^ 2 + x * y + 3 * y ^ 2 + 3 * z ^ 2 + z * w + 3 * w ^ 2 = n

theorem main :
    (∀ A B m n : ℤ, RepQ A B m → RepQ A B n → RepQ A B (m * n)) ∧
    (Rep37 3 ∧ Rep37 7 ∧ ¬ Rep37 21) ∧
    (Rep313 3 ∧ Rep313 7 ∧ ¬ Rep313 21) := by
  sorry

end OMA.S_mo_89054
