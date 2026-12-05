import Mathlib

/-!
# Euler's integral for the harmonic numbers

Source: https://mathoverflow.net/questions/428554
Credit: @zarnab222-dev

The question recalls how the harmonic numbers H_n = sum of 1/k for k = 1..n are extended to
non-integer n, starting from Euler's integral: H_n := H_n^(1) = integral over [0,1] of
(1 - x^n)/(1 - x) dx = gamma + psi_0(n+1). This file states the first equality, the integral
representation, for every natural number n. The integrand is the real function
(1 - x^n)/(1 - x) (its value at the single point x = 1 does not affect the integral). The
digamma form and the question about extending G_n^(r) are not addressed.
-/

namespace OMA.S_mo_428554

theorem main : ∀ n : ℕ,
    ∫ x in (0 : ℝ)..1, (1 - x ^ n) / (1 - x) = ∑ k ∈ Finset.Icc 1 n, (1 : ℝ) / k := by
  sorry

end OMA.S_mo_428554
