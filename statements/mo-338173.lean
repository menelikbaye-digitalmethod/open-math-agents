import Mathlib

/-!
# Fermat curve modulo S_3: the Newton recursion for the polynomials p_n(e_1, e_2, e_3)

Let e_1 = x+y+z, e_2 = xy+xz+yz, e_3 = xyz. The question defines polynomials p_n(e_1, e_2, e_3)
by p_1 = e_1, p_2 = e_1^2 - 2 e_2, p_3 = e_1^3 - 3 e_1 e_2 + 3 e_3 and
p_{n+1} = e_1 p_n - e_2 p_{n-1} + e_3 p_{n-2}, so that the quotient of the Fermat curve
x^n + y^n + z^n = 0 by S_3 is the curve p_n = 0.

This formalizes only that algebraic claim: the polynomial sequence defined by exactly these
initial values and this recursion (here `P e1 e2 e3 k` is p_{k+1}) evaluates, at integers
x, y, z and their elementary symmetric functions, to the power sum x^n + y^n + z^n for every
n >= 1. The Mordell/Faltings finiteness discussion and the question about non-trivial rational
points for large n are not formalized.

Source: https://mathoverflow.net/questions/338173

Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.
-/

namespace OMA.S_mo_338173

/-- `P e1 e2 e3 k` is the question's `p_(k+1)`, defined by its initial values and the recursion
`p_{n+1} = e_1 p_n - e_2 p_{n-1} + e_3 p_{n-2}`. -/
def P (e1 e2 e3 : ℤ) : ℕ → ℤ
  | 0 => e1
  | 1 => e1 ^ 2 - 2 * e2
  | 2 => e1 ^ 3 - 3 * e1 * e2 + 3 * e3
  | k + 3 => e1 * P e1 e2 e3 (k + 2) - e2 * P e1 e2 e3 (k + 1) + e3 * P e1 e2 e3 k

theorem main : ∀ x y z : ℤ, ∀ n : ℕ, 1 ≤ n →
    P (x + y + z) (x * y + x * z + y * z) (x * y * z) (n - 1) = x ^ n + y ^ n + z ^ n := by sorry

end OMA.S_mo_338173
