import Mathlib

/-!
# Three polynomial families of Erdős–Straus solutions for a ≡ 1 (mod 4)

Source: https://arxiv.org/abs/2508.07383, equations (4)–(6) and Cases 1–3 of the proof of
Theorem 4, equations (22)–(33) (Bilal Ghermoul, Exact Polynomial Families Solving the
Erdős–Straus Equation)

For positive integers x, y, z put
p1(x, y, z) = x(4yz − 1) − yz, p2(x, y, z) = x(4yz − z − 1) − yz and
p3(x, y, z) = x(8y − 3) − 6y + 2. The abstract states that each of the first three
polynomials, inserted into a = 4p_i(x, y, z) + 1, always gives a value of a for which the
Erdős–Straus equation 4/a = 1/b + 1/c + 1/d has an explicit solution. Following
Conjecture 1 of the paper, the solution is required to consist of distinct positive
integers b, c, d. The equation is read in the rationals.
-/

namespace OMA.S_arxiv_2508_07383

/-- The polynomial p1 of equation (4). -/
def p1 (x y z : ℤ) : ℤ := x * (4 * y * z - 1) - y * z

/-- The polynomial p2 of equation (5). -/
def p2 (x y z : ℤ) : ℤ := x * (4 * y * z - z - 1) - y * z

/-- The polynomial p3 of equation (6); it does not depend on z. -/
def p3 (x y _z : ℤ) : ℤ := x * (8 * y - 3) - 6 * y + 2

/-- The Erdős–Straus equation 4/a = 1/b + 1/c + 1/d has a solution in pairwise distinct
positive integers b, c, d. -/
def ErdosStrausSolvable (a : ℤ) : Prop :=
  ∃ b c d : ℤ, 0 < b ∧ 0 < c ∧ 0 < d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
    (4 : ℚ) / a = 1 / b + 1 / c + 1 / d

theorem main : ∀ x y z : ℤ, 1 ≤ x → 1 ≤ y → 1 ≤ z →
    ErdosStrausSolvable (4 * p1 x y z + 1) ∧ ErdosStrausSolvable (4 * p2 x y z + 1) ∧
      ErdosStrausSolvable (4 * p3 x y z + 1) := by
  sorry

end OMA.S_arxiv_2508_07383
