import Mathlib

/-!
# Is there an integer-valued quadratic polynomial P(x,y) such that {P(x,y)+2^k} is the set of positive integers?

Source: https://mathoverflow.net/questions/390459
Credit: @JeremyDevs

Question (MathOverflow 390459, Zhi-Wei Sun, 2021), Question 1. Let `ℕ = {0, 1, 2, ...}` and
`ℤ⁺ = {1, 2, 3, ...}`. A polynomial `P(x,y)` is integer-valued if `P(x,y) ∈ ℤ` for all
`x, y ∈ ℤ`. Is there an integer-valued quadratic polynomial `P(x,y)` such that
`{P(x,y) + 2^k : x, y ∈ ℤ and k ∈ ℕ} = ℤ⁺`?

`main` states the affirmative answer to Question 1 (the title question); the source's Question 2
proposes the candidate `x(3x+1)/2 + y(7y+1)/2`.

Conventions:
* A quadratic polynomial in `x, y` is given by rational coefficients
  `a x^2 + b x y + c y^2 + d x + e y + f` with `(a, b, c) ≠ (0, 0, 0)`; integer-valued polynomials
  have rational coefficients, so nothing is lost.
* The set equality is stated as: an integer `n` is positive if and only if it is of the form
  `P(x,y) + 2^k`.
-/

namespace OMA.S_mo_390459

/-- There is an integer-valued quadratic polynomial `P(x,y)` such that the numbers
`P(x,y) + 2^k` (`x, y ∈ ℤ`, `k ∈ ℕ`) are exactly the positive integers. -/
theorem main : ∃ a b c d e f : ℚ, (a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) ∧
    (∀ x y : ℤ, ∃ z : ℤ, a * x ^ 2 + b * x * y + c * y ^ 2 + d * x + e * y + f = z) ∧
    ∀ n : ℤ, 0 < n ↔ ∃ (x y : ℤ) (k : ℕ),
      a * x ^ 2 + b * x * y + c * y ^ 2 + d * x + e * y + f + 2 ^ k = n := by
  sorry

end OMA.S_mo_390459
