import Mathlib

/-!
# Gaussian integrals of polynomials via the exponential of a differential operator

Source: https://mathoverflow.net/questions/273830
Credit: @zarnab222-dev

The source quotes the identity: the integral of f(x) exp(-(1/2) sum A_ij x_i x_j) over R^n equals
sqrt((2 pi)^n / det A) times exp((1/2) sum (A^-1)_ij d_i d_j) f evaluated at x = 0, the exponential of the
differential operator being a power series, and notes: Polynomials are fine.
This states the one-dimensional case n = 1 (A = (a) with a > 0) for every real polynomial f: the integral of
f(x) exp(-(1/2) a x^2) over the real line equals sqrt(2 pi / a) times the sum over k of
(1/(2a))^k / k! times the 2k-th derivative of f at 0. The power series terminates for a polynomial; the sum
runs over k <= natDegree f, which contains every k with 2k <= natDegree f (the other terms vanish).
-/

namespace OMA.S_mo_273830

open Polynomial

theorem main : ∀ a : ℝ, 0 < a → ∀ f : Polynomial ℝ,
    ∫ x : ℝ, f.eval x * Real.exp (-(1 / 2) * a * x ^ 2) =
      Real.sqrt (2 * Real.pi / a) *
        ∑ k ∈ Finset.range (f.natDegree + 1),
          (1 / (2 * a)) ^ k / (k.factorial : ℝ) * (derivative^[2 * k] f).eval 0 := by
  sorry

end OMA.S_mo_273830
