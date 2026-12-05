import Mathlib

/-!
# OEIS A324250: Markoff triples and the Frobenius-Markoff uniqueness conjecture

Source: https://oeis.org/A324250
-- Credit: @max-otc

A324250(n) = 3*m(n) - 2, where m(n) = A002559(n) is the n-th Markoff number (offset 1).
The comments say that the indefinite binary quadratic form
F(n,x,y) = x^2 - 3*m(n)*x*y + y^2, representing -m(n)^2, determines the Markoff triples
(x(n), y(n), m(n)) with x(n) < y(n) < m(n) for n >= 3, while x(n) = y(n) = 1 for n = 1 and 2.
The Frobenius-Markoff conjecture is that this solution is unique.

Conventions: a Markoff number is a positive integer that occurs in a solution of
x^2 + y^2 + z^2 = 3*x*y*z in positive integers. The claim is made for every index n, so it is
stated for every Markoff number m. The indices n = 1, 2 correspond to m = 1, 2, and the
indices n >= 3 correspond to the Markoff numbers m > 2. The equation F(n,x,y) = -m^2 is
taken over the integers, with x and y positive.

* For m > 2 there is exactly one pair (x, y) with 0 < x < y < m and F(x,y) = -m^2.
* For m = 1 or m = 2 the solution is x = y = 1. Uniqueness here is among pairs with
  0 < x <= y <= m.
-/

namespace OMA.S_oeis_a324250

/-- `m` is a Markoff number (a term of A002559): `m` is positive and belongs to a solution of
`x^2 + y^2 + m^2 = 3*x*y*m` in positive integers. -/
def IsMarkoff (m : ℕ) : Prop :=
  0 < m ∧ ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x ^ 2 + y ^ 2 + m ^ 2 = 3 * x * y * m

/-- The binary quadratic form `x^2 - 3*m*x*y + y^2`, evaluated over the integers. -/
def F (m x y : ℤ) : ℤ := x ^ 2 - 3 * m * x * y + y ^ 2

theorem main :
    ∀ m : ℕ, IsMarkoff m →
      (2 < m → ∃! p : ℕ × ℕ, 0 < p.1 ∧ p.1 < p.2 ∧ p.2 < m ∧
        F (m : ℤ) (p.1 : ℤ) (p.2 : ℤ) = -(m : ℤ) ^ 2) ∧
      (m ≤ 2 → ∀ p : ℕ × ℕ, (0 < p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ m ∧
        F (m : ℤ) (p.1 : ℤ) (p.2 : ℤ) = -(m : ℤ) ^ 2) ↔ p = (1, 1)) := by
  sorry

end OMA.S_oeis_a324250
