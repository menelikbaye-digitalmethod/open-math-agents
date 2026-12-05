import Mathlib

/-!
# Parametrizations of Pythagorean quadruples

Source: https://mathoverflow.net/questions/65799
Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.

The question compares two (unscaled) parametrizations of `a² + b² + c² = d²`: the MathWorld one
`(2mp, 2np, p² - (m² + n²), p² + (m² + n²))` and the Wikipedia one
`(m² + n² - p² - q², 2(mq + np), 2(nq - mp), m² + n² + p² + q²)`.
Formalized, over the integers: (1) both parametrizations satisfy the equation identically;
(2) the Wikipedia one gives a quadruple with entries `{3, 8, 36}` and `37` at `(m,n,p,q) = (2,4,-1,4)`;
(3) the MathWorld one misses the quadruple `36² + 8² + 3² = 37²`: no integers `m n p` with
`d = 37` give `{|a|, |b|, |c|} = {3, 8, 36}` as a multiset.
NOT formalized: the actual question (a method to prove surjectivity of a parametrization), nor
surjectivity of the Wikipedia parametrization, nor the scaled version (with a common factor).
-/

namespace OMA.S_mo_65799

theorem main :
    (∀ m n p : ℤ, (2 * m * p) ^ 2 + (2 * n * p) ^ 2 + (p ^ 2 - (m ^ 2 + n ^ 2)) ^ 2
        = (p ^ 2 + (m ^ 2 + n ^ 2)) ^ 2) ∧
    (∀ m n p q : ℤ, (m ^ 2 + n ^ 2 - p ^ 2 - q ^ 2) ^ 2 + (2 * (m * q + n * p)) ^ 2
        + (2 * (n * q - m * p)) ^ 2 = (m ^ 2 + n ^ 2 + p ^ 2 + q ^ 2) ^ 2) ∧
    ((2 : ℤ) ^ 2 + 4 ^ 2 - (-1) ^ 2 - 4 ^ 2 = 3 ∧ 2 * (2 * 4 + 4 * (-1)) = 8 ∧
      2 * (4 * 4 - 2 * (-1)) = 36 ∧ (2 : ℤ) ^ 2 + 4 ^ 2 + (-1) ^ 2 + 4 ^ 2 = 37) ∧
    ¬ ∃ m n p : ℤ, p ^ 2 + (m ^ 2 + n ^ 2) = 37 ∧
        ({|2 * m * p|, |2 * n * p|, |p ^ 2 - (m ^ 2 + n ^ 2)|} : Multiset ℤ) = {3, 8, 36} := by
  sorry

end OMA.S_mo_65799
