import Mathlib

/-!
# The integral identity in Montgomery and Vaughan's Mertens estimate

Source: https://mathoverflow.net/questions/373562
Credit: @harryxo

The question asks how to justify the displayed identity in the proof of
Theorem 2.7(e) of Multiplicative Number Theory I. For every real δ > 0,
the integral of the partial sums of Λ(n)/(n log n) against the density
δ x^(-(1+δ)) on x ≥ 1 equals the Dirichlet series at δ, and both equal
log ζ(1+δ).

Formalization notes:
* The partial sum over positive integers n ≤ x uses the natural floor of x.
  A coefficient at n = 0 or 1 contributes zero, since Λ vanishes there.
  This represents the usual omission of those indices in the log series.
* The integral is the real Lebesgue integral over (1, ∞). Its finite
  endpoint has measure zero, and the negative real power is the reciprocal
  of x^(1+δ).
* Mathlib defines ζ as a complex function. At the real argument 1 + δ
  its value is real and positive, so its real part goes into the real
  logarithm.
* A disproof would give a positive δ at which one of the displayed
  equalities fails.
-/

open scoped BigOperators

namespace OMA.S_mo_373562

noncomputable def coefficient (n : ℕ) : ℝ :=
  ArithmeticFunction.vonMangoldt n / ((n : ℝ) * Real.log n)

theorem main : ∀ δ : ℝ, 0 < δ →
    δ * (∫ x in Set.Ioi (1 : ℝ),
      (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, coefficient n) * x ^ (-(δ + 1))) =
        (∑' n : ℕ, ArithmeticFunction.vonMangoldt n / ((n : ℝ) ^ (1 + δ) * Real.log n)) ∧
    (∑' n : ℕ, ArithmeticFunction.vonMangoldt n / ((n : ℝ) ^ (1 + δ) * Real.log n)) =
      Real.log (riemannZeta ((1 + δ : ℝ) : ℂ)).re := by
  sorry

end OMA.S_mo_373562
