import Mathlib

/-!
# The number 1680 and Lagrange's four-square theorem

Source: https://mathoverflow.net/questions/302507

Credit: @max-otc

Claim (question, expected answer yes): every natural number n (including 0) can be written as
x^2+y^2+z^2+w^2 with x,y,z,w natural numbers such that x^4 + 1680*y^3*z is a perfect square.
Conventions: ℕ = {0,1,2,...}; the square condition is IsSquare in ℕ.
Not stated here: the auxiliary counting function a(n) and the listed computational data.
-/

namespace OMA.S_mo_302507

theorem main : ∀ n : ℕ, ∃ x y z w : ℕ,
    n = x^2 + y^2 + z^2 + w^2 ∧ IsSquare (x^4 + 1680 * y^3 * z) := by
  sorry

end OMA.S_mo_302507
