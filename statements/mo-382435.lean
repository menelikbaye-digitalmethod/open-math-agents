import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Combinatorics.Enumerative.Stirling

/-!
# To which value does this infinite sum of power series coefficients converge?

Source: https://mathoverflow.net/questions/382435

The post asks for a simplification of (1) or an analytic value of (2).
This statement gives a recurrence for the first alternative, for every positive index.
In `coefficient n`, the index in the post is `m = n + 1`. The outer sum
uses `j + 1` in place of the post's `j`. The inner sum reverses the
post's index so that `k + 1` is the second argument of its Stirling
number. The Gamma factors at positive integers are written as factorials.

The recurrence computes polynomials in an indeterminate `X`. Each step uses
the previous two polynomials and one polynomial derivative. Evaluating the
result at `1 / (e - 1)` gives the coefficient after the elementary parity
term is included. The recurrence has no binomial, Stirling, or factorial terms.
-/

open scoped BigOperators
open Finset Polynomial

namespace OMA.S_mo_382435

noncomputable def coefficient (n : ℕ) : ℝ :=
  ((-1 : ℝ) ^ (n + 1) - 1) / (n + 1 : ℕ) -
    ∑ j ∈ range (n + 1), (n.choose j : ℝ) *
      ((-2 : ℝ) ^ (j + 1) / ((j + 1).factorial : ℝ)) *
      ∑ k ∈ range (j + 1),
        (k.factorial : ℝ) * ((j + 1).stirlingSecond (k + 1) : ℝ) /
          (Real.exp 1 - 1) ^ (k + 1)

noncomputable def coefficientPolynomial : ℕ → ℝ[X]
  | 0 => 0
  | 1 => -2 * X
  | n + 2 =>
    ((n : ℝ) + 2)⁻¹ •
      ((2 * ((n : ℝ) + 1)) • coefficientPolynomial (n + 1) -
        (n : ℝ) • coefficientPolynomial n -
        2 * X * (1 + X) * (coefficientPolynomial (n + 1)).derivative)

theorem main :
    ∀ n : ℕ, coefficient n =
      ((-1 : ℝ) ^ (n + 1) - 1) / (n + 1 : ℕ) -
        (coefficientPolynomial (n + 1)).eval ((Real.exp 1 - 1)⁻¹) := by sorry

end OMA.S_mo_382435
