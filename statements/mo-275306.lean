import Mathlib

namespace OMA.S_mo_275306

/-- Source: https://mathoverflow.net/questions/275306
For 0 < alpha < 1, the weighted continuous power-law covariance integral
has scaling exponent 2-alpha. It equals the usual weighted integral after
splitting the integrand into N*x^(-alpha)-x^(1-alpha). This calculation does
not prove a stochastic variance asymptotic or a discrete-sum estimate. -/
theorem main : ∀ (alpha N : ℝ) (ha0 : 0 < alpha) (ha1 : alpha < 1) (hN : 0 < N),
    N * (∫ x in (0 : ℝ)..N, x ^ (-alpha)) -
        (∫ x in (0 : ℝ)..N, x ^ (1-alpha)) =
      N ^ (2-alpha) / ((1-alpha)*(2-alpha)) := by
  sorry

end OMA.S_mo_275306
