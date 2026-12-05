import Mathlib

/-!
# Gaussian concentration/isoperimetric inequality with correlated Gaussian measure

Source: https://mathoverflow.net/questions/380248 (CC BY-SA 4.0).

Consider a centered multivariate Gaussian vector `X ~ N(0, S)` on `ℝⁿ` (`EuclideanSpace ℝ (Fin n)`)
with possibly correlated coordinates (`S.PosSemidef`).
1. Log-sum-exp concentration (the question's dimension-independent example): for any probability
   weights `w : Fin n → ℝ` (`0 ≤ w i`, `∑ i, w i = 1`) and `F(x) = log (∑ i, w i * exp (x i))`,
   assuming only the marginal variance bound `∀ i, S i i ≤ C ^ 2` (`0 < C`), `F(X) - E[F(X)]`
   is sub-Gaussian at scale `O(C)` uniformly in the dimension `n` and arbitrary correlations of `S`,
   and satisfies `E[exp (t * F(X))] ≤ exp (C ^ 2 * t ^ 2 / 2)` for `1 ≤ t` or `t ≤ 0`.
2. General correlated Gaussian concentration (via Bakry-Emery / covariance operator bound): for any
   `L`-Lipschitz function `F : EuclideanSpace ℝ (Fin n) → ℝ` and any `S.PosSemidef` satisfying the
   spectral bound `∀ v, v.ofLp ⬝ᵥ S *ᵥ v.ofLp ≤ σ ^ 2 * ‖v‖ ^ 2` (`0 ≤ σ`), `F(X) - E[F(X)]`
   satisfies sub-Gaussian MGF and tail concentration at scale `O(L * σ)`.
-/

namespace OMA.S_mo_380248

open MeasureTheory ProbabilityTheory Finset
open scoped NNReal Matrix

/-- Log-sum-exp function weighted by `w` on `EuclideanSpace ℝ (Fin n)`. -/
noncomputable def logSumExp {n : ℕ} (w : Fin n → ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  Real.log (∑ i : Fin n, w i * Real.exp (x i))

/-- Uniform sub-Gaussian concentration for correlated Gaussians:
(1) dimension-independent log-sum-exp MGF, tail, and unshifted exponential moment bounds under
marginal variance bound `S i i ≤ C ^ 2`;
(2) general Lipschitz Gaussian concentration under covariance operator bound `λ_max(S) ≤ σ ^ 2`. -/
theorem main :
    (∀ (n : ℕ) (w : Fin n → ℝ) (S : Matrix (Fin n) (Fin n) ℝ) (C : ℝ),
      0 < C → (∀ i, 0 ≤ w i) → (∑ i, w i) = 1 →
      S.PosSemidef → (∀ i, S i i ≤ C ^ 2) →
      let μ := multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) S
      (∀ t : ℝ,
        ∫ x, Real.exp (t * (logSumExp w x - ∫ y, logSumExp w y ∂μ)) ∂μ ≤
          Real.exp (((Real.pi / 2) * C) ^ 2 * t ^ 2 / 2)) ∧
      (∀ u : ℝ, 0 ≤ u →
        μ.real {x | u ≤ |logSumExp w x - ∫ y, logSumExp w y ∂μ|} ≤
          2 * Real.exp (-2 * u ^ 2 / (Real.pi ^ 2 * C ^ 2))) ∧
      (∀ t : ℝ, 1 ≤ t ∨ t ≤ 0 →
        ∫ x, Real.exp (t * logSumExp w x) ∂μ ≤ Real.exp (C ^ 2 * t ^ 2 / 2))) ∧
    (∀ (n : ℕ) (S : Matrix (Fin n) (Fin n) ℝ) (σ : ℝ) (L : ℝ≥0)
      (F : EuclideanSpace ℝ (Fin n) → ℝ),
      0 ≤ σ → S.PosSemidef →
      (∀ v : EuclideanSpace ℝ (Fin n), v.ofLp ⬝ᵥ S *ᵥ v.ofLp ≤ σ ^ 2 * ‖v‖ ^ 2) →
      LipschitzWith L F →
      let μ := multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) S
      (∀ t : ℝ,
        ∫ x, Real.exp (t * (F x - ∫ y, F y ∂μ)) ∂μ ≤
          Real.exp (((Real.pi / 2) * (L : ℝ) * σ) ^ 2 * t ^ 2 / 2)) ∧
      (∀ u : ℝ, 0 ≤ u →
        μ.real {x | u ≤ F x - ∫ y, F y ∂μ} ≤
          Real.exp (-2 * u ^ 2 / (Real.pi ^ 2 * (L : ℝ) ^ 2 * σ ^ 2)))) := by
  sorry

end OMA.S_mo_380248
