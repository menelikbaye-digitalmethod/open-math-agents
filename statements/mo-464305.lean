import Mathlib

/-!
# Deriving the distribution of standardized variables with empirical mean and standard deviation

Source: https://mathoverflow.net/questions/464305

Given `N ≥ 2` i.i.d. Gaussian random variables `X_1, ..., X_N ~ N(μ, σ²)` with `σ > 0`, define the
empirical mean `μ̂ = (1/N) ∑ X_j`, empirical standard deviation
`σ̂ = √((1/N) ∑ (X_j - μ̂)²)`, and empirically standardized variables
`Z_i = (X_i - μ̂) / σ̂`.

We formalize both the joint geometric characterization (from the MathOverflow discussion) and the
exact marginal distribution of each `Z_i`:
1. Almost surely, `∑ Z_j = 0` and `∑ Z_j² = N` (so `Z` lies on the `(N - 2)`-sphere of radius `√N`
   in the hyperplane orthogonal to `e = (1, ..., 1)`).
2. The joint law of `Z` is invariant under every orthogonal transformation `R ∈ O(N)` fixing `e`.
3. Each coordinate `Z_i` has the exact law `empiricalStdLaw N`:
   - for `N = 2`, the uniform distribution on `{-1, 1}`;
   - for `N ≥ 3`, the continuous distribution on `(-√(N - 1), √(N - 1))` with density
     `p_N(t) = (Γ((N - 1)/2) / (√(π(N - 1)) Γ((N - 2)/2))) (1 - t² / (N - 1))^((N - 4)/2)`
     (a rescaled symmetric `Beta((N - 2)/2, (N - 2)/2)` distribution).
-/

namespace OMA.S_mo_464305

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

/-- The empirical mean `μ̂ = (1 / N) ∑ j, x j`. -/
noncomputable def empiricalMean {N : ℕ} (x : Fin N → ℝ) : ℝ :=
  (∑ j : Fin N, x j) / (N : ℝ)

/-- The empirical standard deviation `σ̂ = √((1 / N) ∑ j, (x j - μ̂)²)`. -/
noncomputable def empiricalStd {N : ℕ} (x : Fin N → ℝ) : ℝ :=
  Real.sqrt ((∑ j : Fin N, (x j - empiricalMean x) ^ 2) / (N : ℝ))

/-- The empirically standardized coordinate `z_i = (x_i - μ̂) / σ̂`. -/
noncomputable def empiricalStandardize {N : ℕ} (x : Fin N → ℝ) (i : Fin N) : ℝ :=
  (x i - empiricalMean x) / empiricalStd x

/-- The probability density function of `z_i` for `N ≥ 3`, supported on `(-√(N - 1), √(N - 1))`. -/
noncomputable def empiricalStdPDF (N : ℕ) (t : ℝ) : ℝ :=
  if |t| < Real.sqrt ((N : ℝ) - 1) then
    (Real.Gamma (((N : ℝ) - 1) / 2) /
      (Real.sqrt (Real.pi * ((N : ℝ) - 1)) * Real.Gamma (((N : ℝ) - 2) / 2))) *
      (1 - t ^ 2 / ((N : ℝ) - 1)) ^ (((N : ℝ) - 4) / 2)
  else
    0

/-- The exact marginal probability distribution of `z_i` for any fixed sample size `N ≥ 2`:
uniform on `{-1, 1}` when `N = 2`, and with density `empiricalStdPDF N` when `N ≥ 3`. -/
noncomputable def empiricalStdLaw (N : ℕ) : Measure ℝ :=
  if N = 2 then
    (1 / 2 : ℝ≥0∞) • Measure.dirac (-1) + (1 / 2 : ℝ≥0∞) • Measure.dirac 1
  else
    volume.withDensity (fun t ↦ ENNReal.ofReal (empiricalStdPDF N t))

/-- For `N ≥ 2` i.i.d. `N(μ, σ²)` random variables with `σ > 0`, the empirically standardized
vector `Z` lies almost surely on the sphere `∑ Z_j² = N` in the hyperplane `∑ Z_j = 0`, its joint
law is invariant under all orthogonal transformations fixing `(1, ..., 1)`, and every coordinate
`Z_i` has exact law `empiricalStdLaw N`. -/
theorem main :
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (N : ℕ) (_ : 2 ≤ N) (μ σ : ℝ) (_ : 0 < σ)
      (X : Fin N → Ω → ℝ),
      iIndepFun X P →
      (∀ i : Fin N, HasLaw (X i) (gaussianReal μ ⟨σ ^ 2, sq_nonneg σ⟩) P) →
      let Z : Ω → Fin N → ℝ := fun ω i ↦ empiricalStandardize (fun j ↦ X j ω) i
      (∀ᵐ ω ∂P, (∑ j : Fin N, Z ω j) = 0 ∧ (∑ j : Fin N, (Z ω j) ^ 2) = (N : ℝ)) ∧
      (∀ (R : EuclideanSpace ℝ (Fin N) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin N)),
        R (WithLp.toLp 2 (fun _ : Fin N ↦ (1 : ℝ))) =
          WithLp.toLp 2 (fun _ : Fin N ↦ (1 : ℝ)) →
        P.map (fun ω ↦ R (WithLp.toLp 2 (Z ω))) = P.map (fun ω ↦ WithLp.toLp 2 (Z ω))) ∧
      (∀ i : Fin N, HasLaw (fun ω ↦ Z ω i) (empiricalStdLaw N) P) := by
  sorry

end OMA.S_mo_464305
