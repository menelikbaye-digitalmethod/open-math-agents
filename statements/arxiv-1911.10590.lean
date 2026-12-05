import Mathlib

/-!
# Lehmer's number is the smallest Salem number

Source: https://arxiv.org/abs/1911.10590
(A proof of the Conjecture of Lehmer)
Credit: @faddat

From the abstract: the set of Salem numbers is shown to be bounded from below by the
Perron number theta_31^(-1) = 1.08545...; whether Lehmer's number is the smallest Salem
number remains open.

The statement formalised is the affirmative answer, the classical conjecture that
Lehmer's number is the smallest Salem number.

Definitions. A Salem number is a real algebraic integer tau > 1 all of whose other
conjugates have absolute value at most 1, with at least one conjugate of absolute value
exactly 1. Lehmer's number, approximately 1.17628, is the unique real root greater than 1
of Lehmer's polynomial
  x^10 + x^9 - x^7 - x^6 - x^5 - x^4 - x^3 + x + 1.
-/

namespace OMA.S_arxiv_1911_10590

open Polynomial in
/-- Lehmer's polynomial. -/
noncomputable def lehmerPoly : Polynomial ℤ :=
  X ^ 10 + X ^ 9 - X ^ 7 - X ^ 6 - X ^ 5 - X ^ 4 - X ^ 3 + X + 1

/-- `τ` is a Salem number. -/
def IsSalem (τ : ℝ) : Prop :=
  1 < τ ∧ IsIntegral ℤ τ ∧
    (∀ z : ℂ, Polynomial.aeval z (minpoly ℤ τ) = 0 → z ≠ (τ : ℂ) → ‖z‖ ≤ 1) ∧
    (∃ z : ℂ, Polynomial.aeval z (minpoly ℤ τ) = 0 ∧ ‖z‖ = 1)

/-- Conjecture: the real root `L > 1` of Lehmer's polynomial is a lower bound for all
Salem numbers (it is itself a Salem number). -/
theorem main : ∀ L : ℝ, 1 < L → Polynomial.aeval L lehmerPoly = 0 →
    ∀ τ : ℝ, IsSalem τ → L ≤ τ := by
  sorry

end OMA.S_arxiv_1911_10590
