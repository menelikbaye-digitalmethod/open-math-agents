import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Degree.Definitions
import Mathlib.Data.Real.Basic

/-!
# Finding the minimal representation of polynomials as a linear combination of shifted monomials

Source: https://mathoverflow.net/questions/489476.
Credit: @yhay81

The question asks how to compute, from the coefficients of a real polynomial `P`, a
representation `P(x) = ∑ d_i (x - h_i)^i` with the least number of nonzero coefficients `d_i`,
and gives the example
`3x^6 - 36x^5 + 180x^4 - 480x^3 + 719x^2 - 586x + 167 = 3(x - 2)^6 - (x + 5)^2`.
An answer observes that `P(x) = c_n (x + c_{n-1}/(n c_n))^n + P_1(x)` with `deg P_1 ≤ n - 2`,
so that iterating writes every real polynomial of degree `n` as a sum of at most
`⌈(n+1)/2⌉` shifted monomials `d (x - h)^k`.

Stated here: the example identity of the question, and the bound of the answer, for every real
polynomial `P` (with `n = natDegree P`, and `⌈(n+1)/2⌉ = (n+2)/2` in natural-number division; a
shifted monomial `d (x - h)^k` is a triple `(d, h, k)`).

Not stated here: the minimal number of terms for a given `P` and an algorithm computing it, and
the answer's remark that `⌈(n+1)/2⌉` is generically optimal.
-/

namespace OMA.S_mo_489476

open Polynomial

/-- The example of the question, and: every real polynomial of degree `n` is a sum of at most
`⌈(n+1)/2⌉` shifted monomials `d (X - h)^k`. -/
theorem main :
    (3 * X ^ 6 - 36 * X ^ 5 + 180 * X ^ 4 - 480 * X ^ 3 + 719 * X ^ 2 - 586 * X + 167 : ℝ[X]) =
      3 * (X - 2) ^ 6 - (X + 5) ^ 2 ∧
    ∀ P : ℝ[X], ∃ L : List (ℝ × ℝ × ℕ), L.length ≤ (P.natDegree + 2) / 2 ∧
      P = (L.map (fun t => C t.1 * (X - C t.2.1) ^ t.2.2)).sum := by
  sorry

end OMA.S_mo_489476
