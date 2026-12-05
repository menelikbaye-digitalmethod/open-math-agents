import Mathlib

/-!
# Integral of the square of a conical associated Legendre function

Source: https://mathoverflow.net/questions/368914/integral-of-legendres-function
Credit: @parton69

The source asks for a formula for the integral from a to 1 of the square of the
associated Legendre function of the first kind, with all natural orders m,
all real t, degree -1/2+it, and -1<a<1. On the real interval we use the
Ferrers normalization of DLMF 14.3.4, with the continuous endpoint value.
For y=(1-x)/2 the two upper hypergeometric parameters are m+1/2±it.
The gamma quotient in 14.3.4 pairs to (-1)^m times the positive product in
`coefficient m t 0`, and its sign cancels the prefactor (-1)^m. The
remaining powers and regularized factorials are retained in the definitions.

The formula takes coefficients of a polynomial and evaluates its antiderivative
at b=(1-a)/2. An explicit error bound brackets the integral, and the same
formula attains any positive tolerance by increasing the truncation order.
-/

open MeasureTheory
open scoped BigOperators

namespace OMA.S_mo_368914

/-- Coefficients of the regularized hypergeometric series in the conical Ferrers function. -/
noncomputable def coefficient (m : ℕ) (t : ℝ) : ℕ → ℝ
  | 0 => (∏ j ∈ Finset.range m, (((j : ℝ) + 1 / 2)^2 + t^2)) / (m.factorial : ℝ)
  | n + 1 => coefficient m t n *
      ((((n : ℝ) + m + 1 / 2)^2 + t^2) / ((n + 1) * ((n : ℝ) + m + 1)))

noncomputable def term (m : ℕ) (t y : ℝ) (n : ℕ) : ℝ := coefficient m t n * y^n
noncomputable def series (m : ℕ) (t y : ℝ) : ℝ := ∑' n, term m t y n

/-- Ferrers P of order m and degree -1/2+it on -1<x<1, with its continuous value at 1.
The paired hypergeometric factors are real and positive. See DLMF 14.3.4. -/
noncomputable def conical (m : ℕ) (t x : ℝ) : ℝ :=
  let y := (1-x)/2
  Real.sqrt ((y*(1-y))^m) * series m t y

noncomputable def partialPoly (m : ℕ) (t : ℝ) (N : ℕ) : Polynomial ℝ :=
  ∑ k ∈ Finset.range N, Polynomial.C (coefficient m t k) * Polynomial.X^k

noncomputable def weightedPoly (m : ℕ) (t : ℝ) (N : ℕ) : Polynomial ℝ :=
  (Polynomial.X * (1 - Polynomial.X))^m * (partialPoly m t N)^2

/-- Twice the definite integral of the weighted polynomial, evaluated by its coefficients. -/
noncomputable def quadrature (m : ℕ) (t b : ℝ) (N : ℕ) : ℝ :=
  2 * (weightedPoly m t N).sum fun k c => c * (b^(k+1)/(k+1))

noncomputable def majorant (m : ℕ) (t b : ℝ) (N : ℕ) : ℝ :=
  b * (1 + ((m : ℝ) + 1 + |t|) / (N + 1))^2

noncomputable def errorBound (m : ℕ) (t b : ℝ) (N : ℕ) : ℝ :=
  let E := term m t b N / (1 - majorant m t b N)
  2 * b * E * (2 * (partialPoly m t N).eval b + E)

theorem main : ∀ (m : ℕ) (t a : ℝ) (ha : -1 < a) (ha' : a < 1),
    let b := (1-a)/2
    let I := ∫ x in a..1, conical m t x^2
    IntervalIntegrable (fun x => conical m t x^2) volume a 1 ∧
    (∀ N, majorant m t b N < 1 → quadrature m t b N ≤ I ∧
      I ≤ quadrature m t b N + errorBound m t b N) ∧
    ∀ ε > 0, ∃ N, majorant m t b N < 1 ∧ errorBound m t b N < ε := by
  sorry

end OMA.S_mo_368914
