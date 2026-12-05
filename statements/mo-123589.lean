import Mathlib

/-!
Source: https://mathoverflow.net/questions/123589
Credit: @joaonevess

The question asks: I would like to know if there's a way to compute or
approximate the following expectation: $\mathbb{E}[(c+e^X)^{-n}]$ where
$X=N(0,\sigma^2)$ and $n,c>0$.

The highest-scoring answer gives a Gaussian-damped Fourier integral with
a Gamma-function kernel. Here v is the positive variance σ² of the normal
distribution. The expectation is integration against Mathlib's centered
real Gaussian law of variance v. Both c and n are positive reals.
The Gamma quotient in the answer is real since the two numerator
arguments are conjugate and the denominator is real. It is expressed
using the real part of the complex quotient. All powers with real
exponents use real powers, all integrals in the answer are over ℝ, and
the factor 1/(2π) is included outside the integral.
-/

namespace OMA.S_mo_123589

open MeasureTheory ProbabilityTheory

noncomputable def gammaQuot (n z : ℝ) : ℂ :=
  Complex.Gamma ((n / 2 : ℝ) + Complex.I * z) *
    Complex.Gamma ((n / 2 : ℝ) - Complex.I * z) / Complex.Gamma n

theorem main : ∀ (c n : ℝ) (v : NNReal), 0 < c → 0 < n → 0 < v →
    (∫ x : ℝ, (c + Real.exp x) ^ (-n) ∂(gaussianReal 0 v)) =
      c ^ (-n / 2) / (2 * Real.pi) *
        (∫ z : ℝ, Real.cos ((Real.log c + (v : ℝ) * n / 2) * z) *
          Real.exp ((v : ℝ) / 2 * (n ^ 2 / 4 - z ^ 2)) * (gammaQuot n z).re) := by
  sorry

end OMA.S_mo_123589
