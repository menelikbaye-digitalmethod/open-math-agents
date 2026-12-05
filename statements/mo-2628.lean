import Mathlib

/-!
# Moments of products of almost independent Gaussians

Source: https://mathoverflow.net/questions/2628
Credit: Sudharsan Rajendiran

Let `X_i` be standard Gaussians, `b = E log |X|`, and suppose the correlations satisfy
`|E X_i X_j| ≤ δ_{|i-j|}` for a fast decreasing sequence `δ_k`; in the asker's application
`δ_k = exp(-c k²)` (which the asker calls a huge overkill). The asker (MathOverflow, 2009) asks
whether there is a constant `C`, depending on `δ` only, such that for all `t_i > 0`,
`E ∏_i |X_i|^{t_i} ≤ exp(b ∑_i t_i + C ∑_i t_i²)`, and expects a positive answer (in the
comments the asker notes that for independent `X_i` it holds for some `C > 0`). We state the
expected positive answer for the asker's application `δ_k = exp(-c k²)`.

Conventions:
* The `X_i` (`i < n`, any `n`) are taken jointly Gaussian (the setting of the asker comments): their joint
  law is `multivariateGaussian 0 S` on `EuclideanSpace ℝ (Fin n)` with a positive semidefinite
  covariance matrix `S` having `S i i = 1` and `|S i j| ≤ exp(-c (i - j)²)`.
* `b = ∫ log |x| d N(0,1)(x)`; powers `|x_i| ^ t_i` are real powers.
* The constant `C` may depend on `c` only (not on `n`, `S` or `t`).
-/

namespace OMA.S_mo_2628

open MeasureTheory ProbabilityTheory

/-- `b = E log |X|` for a standard real Gaussian `X`. -/
noncomputable def bconst : ℝ := ∫ x, Real.log |x| ∂(gaussianReal 0 1)

theorem main :
    ∀ c : ℝ, 0 < c → ∃ C : ℝ, ∀ (n : ℕ) (S : Matrix (Fin n) (Fin n) ℝ), S.PosSemidef →
      (∀ i, S i i = 1) →
      (∀ i j, |S i j| ≤ Real.exp (-c * (((i : ℕ) : ℝ) - ((j : ℕ) : ℝ)) ^ 2)) →
      ∀ t : Fin n → ℝ, (∀ i, 0 < t i) →
        ∫ x, (∏ i, |x i| ^ t i) ∂(multivariateGaussian 0 S) ≤
          Real.exp (bconst * (∑ i, t i) + C * (∑ i, t i ^ 2)) := by
  sorry

end OMA.S_mo_2628
