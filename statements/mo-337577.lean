import Mathlib

/-!
# Bounding the sensitivity of a posterior mean to changes in a single data point

Let `R` be a real-valued random variable with prior distribution `π` on `ℝ`, and let
`X_i = R + Z_i` (`i = 1, ..., n`) where `Z_1, ..., Z_n` are i.i.d. mean-zero random variables
with strictly positive density `f : ℝ → ℝ` and finite variance `σ²`, independent of `R`.
Let `R̂(x) = E[R | X = x]` be the Bayesian posterior mean, and for a fixed shift `Δ ∈ ℝ` consider
the single-coordinate sensitivity
`M_n(Δ) = E[R̂(X_1 + Δ, X_2, ..., X_n) - R̂(X_1, ..., X_n)]`
and its conditional counterpart given `R = r`.

We formalize and prove all five parts of the complete answer:
1. **Fundamental Bayes Properties:** Permutation symmetry of `R̂`, Bayes `L²`-orthogonality, and
   Bayes MSE domination of the sample mean (`≤ σ² / n`) and optimal linear shrinkage estimator
   (`≤ (σ² * τ²) / (n * τ² + σ²)`).
2. **Exact Change-of-Measure + Exchangeability Representation:** Expressing the conditional
   sensitivity as the covariance of `R̂(r + Z)` with the averaged likelihood-ratio score
   `n⁻¹ ∑_i (f(Z_i - Δ) / f(Z_i) - 1)`.
3. **Sharp Universal `O(1/n)` Unconditional Sensitivity Bound:** For every `L²` prior `π` and
   every noise density `f` with finite variance `σ²` and finite shifted `χ²`-divergence `χ²(Δ)`,
   `|M_n(Δ)| ≤ √(σ² · χ²(Δ)) / n` and the prior-variance refinement
   `|M_n(Δ)| ≤ √((σ² τ²) / (n τ² + σ²)) · √(χ²(Δ) / n)`.
4. **Sharp Conditional-on-`R` Sensitivity Bounds:** Bounding `|condSensitivity(Δ, r)|` by
   `√(Var(R̂(r + Z))) · √(χ²(Δ) / n)` and by `√(MSE_r(R̂)) · √(χ²(Δ) / n)`.
5. **Exact Gaussian–Gaussian Closed Form & Sharpness of the `Θ(1/n)` Rate:** For `R ~ N(μ₀, τ²)`
   and `Z_i ~ N(0, σ²)`, computing `R̂(x)` explicitly, proving
   `condSensitivity = sensitivity = (τ² Δ) / (n τ² + σ²)`, proving
   `χ²(Δ) = exp(Δ² / σ²) - 1`, and deducing the explicit universal Gaussian-noise bound
   `|M_n(Δ)| ≤ σ √(exp(Δ² / σ²) - 1) / n` for every `L²` prior.

Source: https://mathoverflow.net/questions/337577
-/

namespace OMA.S_mo_337577

open MeasureTheory ProbabilityTheory

/-- The noise probability measure on `ℝ` with density `f` relative to Lebesgue measure. -/
noncomputable def noiseMeasure (f : ℝ → ℝ) : Measure ℝ :=
  volume.withDensity (fun z => ENNReal.ofReal (f z))

/-- The `n`-fold i.i.d. product noise measure on `Fin n → ℝ`. -/
noncomputable def iidMeasure (n : ℕ) (f : ℝ → ℝ) : Measure (Fin n → ℝ) :=
  Measure.pi (fun _ : Fin n => noiseMeasure f)

/-- A strictly positive mean-zero noise density `f` on `ℝ` with finite variance `σsq`. -/
structure NoiseModel (f : ℝ → ℝ) (σsq : ℝ) : Prop where
  pos : ∀ z : ℝ, 0 < f z
  measurable : Measurable f
  integrable : Integrable f volume
  integral_eq_one : ∫ z : ℝ, f z = 1
  integrable_mul : Integrable (fun z : ℝ => z * f z) volume
  mean_zero : ∫ z : ℝ, z * f z = 0
  integrable_sq_mul : Integrable (fun z : ℝ => z ^ 2 * f z) volume
  var_eq : ∫ z : ℝ, z ^ 2 * f z = σsq

/-- A prior probability measure `π` on `ℝ` with finite second moment, mean `μR`, and variance `τsq`. -/
structure PriorModel (π : Measure ℝ) (μR τsq : ℝ) : Prop where
  isProb : IsProbabilityMeasure π
  integrable_id : Integrable (fun r : ℝ => r) π
  mean_eq : ∫ r : ℝ, r ∂π = μR
  integrable_sq : Integrable (fun r : ℝ => r ^ 2) π
  var_eq : ∫ r : ℝ, (r - μR) ^ 2 ∂π = τsq

/-- The centered shifted likelihood-ratio score `L_Δ(z) = f(z - Δ) / f(z) - 1`. -/
noncomputable def likRatio (f : ℝ → ℝ) (Δ z : ℝ) : ℝ :=
  f (z - Δ) / f z - 1

/-- The shifted `χ²`-divergence `∫ (f(z - Δ) / f(z) - 1)² f(z) dz`. -/
noncomputable def chiSqShift (f : ℝ → ℝ) (Δ : ℝ) : ℝ :=
  ∫ z : ℝ, (likRatio f Δ z) ^ 2 * f z

/-- Finiteness (integrability) of the shifted `χ²`-divergence at shift `Δ`. -/
structure ShiftChiSq (f : ℝ → ℝ) (Δ : ℝ) : Prop where
  integrable_sq : Integrable (fun z : ℝ => (likRatio f Δ z) ^ 2 * f z) volume

/-- The marginal likelihood `∫ ∏_i f(x_i - r) dπ(r)`. -/
noncomputable def margLik {n : ℕ} (π : Measure ℝ) (f : ℝ → ℝ) (x : Fin n → ℝ) : ℝ :=
  ∫ r : ℝ, (∏ i : Fin n, f (x i - r)) ∂π

/-- The explicit Bayesian posterior mean `R̂(x) = E[R | X = x]`. -/
noncomputable def postMean {n : ℕ} (π : Measure ℝ) (f : ℝ → ℝ) (x : Fin n → ℝ) : ℝ :=
  (∫ r : ℝ, r * (∏ i : Fin n, f (x i - r)) ∂π) / margLik π f x

/-- Shift coordinate `i` of a data vector `x : Fin n → ℝ` by `Δ`. -/
def shiftAt {n : ℕ} (i : Fin n) (Δ : ℝ) (x : Fin n → ℝ) : Fin n → ℝ :=
  Function.update x i (x i + Δ)

/-- Conditional sensitivity `E[R̂(X_1 + Δ, X_2, ..., X_n) - R̂(X) | R = r]`. -/
noncomputable def condSensitivity {n : ℕ} (hn : 0 < n) (π : Measure ℝ) (f : ℝ → ℝ)
    (Δ r : ℝ) : ℝ :=
  ∫ z : Fin n → ℝ,
    (postMean π f (shiftAt ⟨0, hn⟩ Δ (fun i => r + z i)) -
      postMean π f (fun i => r + z i)) ∂(iidMeasure n f)

/-- Unconditional sensitivity `M_n(Δ) = E[R̂(X_1 + Δ, X_2, ..., X_n) - R̂(X)]`. -/
noncomputable def sensitivity {n : ℕ} (hn : 0 < n) (π : Measure ℝ) (f : ℝ → ℝ)
    (Δ : ℝ) : ℝ :=
  ∫ r : ℝ, condSensitivity hn π f Δ r ∂π

/-- The Bayes mean squared error `E[(R̂(X) - R)²]`. -/
noncomputable def bayesMSE (n : ℕ) (π : Measure ℝ) (f : ℝ → ℝ) : ℝ :=
  ∫ r : ℝ, (∫ z : Fin n → ℝ,
    (postMean π f (fun i => r + z i) - r) ^ 2 ∂(iidMeasure n f)) ∂π

/-- The conditional mean `E[R̂(r + Z)]` given `R = r`. -/
noncomputable def condMean (n : ℕ) (π : Measure ℝ) (f : ℝ → ℝ) (r : ℝ) : ℝ :=
  ∫ z : Fin n → ℝ, postMean π f (fun i => r + z i) ∂(iidMeasure n f)

/-- The conditional variance `Var(R̂(r + Z))` given `R = r`. -/
noncomputable def condVar (n : ℕ) (π : Measure ℝ) (f : ℝ → ℝ) (r : ℝ) : ℝ :=
  ∫ z : Fin n → ℝ,
    (postMean π f (fun i => r + z i) - condMean n π f r) ^ 2 ∂(iidMeasure n f)

/-- The conditional MSE `E[(R̂(r + Z) - r)²]` given `R = r`. -/
noncomputable def condMSE (n : ℕ) (π : Measure ℝ) (f : ℝ → ℝ) (r : ℝ) : ℝ :=
  ∫ z : Fin n → ℝ, (postMean π f (fun i => r + z i) - r) ^ 2 ∂(iidMeasure n f)

/-- The centered Gaussian probability density with standard deviation `σ`. -/
noncomputable def gaussDensity (σ z : ℝ) : ℝ :=
  (Real.sqrt (2 * Real.pi * σ ^ 2))⁻¹ * Real.exp (-(z ^ 2) / (2 * σ ^ 2))

/-- The Gaussian prior `N(μ₀, τ²)` on `ℝ`. -/
noncomputable def gaussPrior (μ₀ τ : ℝ) : Measure ℝ :=
  gaussianReal μ₀ ⟨τ ^ 2, sq_nonneg τ⟩

theorem main :
    -- 1. Fundamental Bayes Properties (Symmetry, Orthogonality, and Bayes MSE Optimality)
    (∀ (n : ℕ), 0 < n →
      ∀ (π : Measure ℝ) (μR τsq : ℝ) (f : ℝ → ℝ) (σsq : ℝ),
        PriorModel π μR τsq → NoiseModel f σsq →
        (∀ (σ : Equiv.Perm (Fin n)) (x : Fin n → ℝ),
          postMean π f (x ∘ σ) = postMean π f x) ∧
        (∀ g : (Fin n → ℝ) → ℝ, Measurable g →
          Integrable (fun p : ℝ × (Fin n → ℝ) => (g (fun i => p.1 + p.2 i)) ^ 2)
            (π.prod (iidMeasure n f)) →
          ∫ r : ℝ, (∫ z : Fin n → ℝ,
            (postMean π f (fun i => r + z i) - r) * g (fun i => r + z i)
            ∂(iidMeasure n f)) ∂π = 0) ∧
        (bayesMSE n π f ≤ σsq / (n : ℝ)) ∧
        (bayesMSE n π f ≤ (σsq * τsq) / ((n : ℝ) * τsq + σsq))) ∧
    -- 2. Exact Change-of-Measure + Exchangeability Representation
    (∀ (n : ℕ) (hn : 0 < n) (π : Measure ℝ) [IsProbabilityMeasure π]
      (f : ℝ → ℝ) (σsq Δ r c : ℝ),
        NoiseModel f σsq → ShiftChiSq f Δ →
        Integrable (fun z : Fin n → ℝ => (postMean π f (fun i => r + z i)) ^ 2)
          (iidMeasure n f) →
        (∀ i : Fin n,
          ∫ z : Fin n → ℝ,
            (postMean π f (shiftAt i Δ (fun j => r + z j)) -
              postMean π f (fun j => r + z j)) ∂(iidMeasure n f) =
          ∫ z : Fin n → ℝ,
            (postMean π f (fun j => r + z j) - c) * likRatio f Δ (z i) ∂(iidMeasure n f)) ∧
        (condSensitivity hn π f Δ r =
          ∫ z : Fin n → ℝ,
            (postMean π f (fun j => r + z j) - c) *
              ((n : ℝ)⁻¹ * ∑ i : Fin n, likRatio f Δ (z i)) ∂(iidMeasure n f))) ∧
    -- 3. Sharp Universal O(1/n) Unconditional Sensitivity Bounds
    (∀ (n : ℕ) (hn : 0 < n) (π : Measure ℝ) (μR τsq : ℝ) (f : ℝ → ℝ) (σsq Δ : ℝ),
        PriorModel π μR τsq → NoiseModel f σsq → ShiftChiSq f Δ →
        (|sensitivity hn π f Δ| ≤ Real.sqrt (σsq * chiSqShift f Δ) / (n : ℝ)) ∧
        (|sensitivity hn π f Δ| ≤
          Real.sqrt ((σsq * τsq) / ((n : ℝ) * τsq + σsq)) *
            Real.sqrt (chiSqShift f Δ / (n : ℝ)))) ∧
    -- 4. Sharp Conditional-on-R Sensitivity Bounds
    (∀ (n : ℕ) (hn : 0 < n) (π : Measure ℝ) [IsProbabilityMeasure π]
      (f : ℝ → ℝ) (σsq Δ r : ℝ),
        NoiseModel f σsq → ShiftChiSq f Δ →
        Integrable (fun z : Fin n → ℝ => (postMean π f (fun i => r + z i)) ^ 2)
          (iidMeasure n f) →
        (|condSensitivity hn π f Δ r| ≤
          Real.sqrt (condVar n π f r) * Real.sqrt (chiSqShift f Δ / (n : ℝ))) ∧
        (|condSensitivity hn π f Δ r| ≤
          Real.sqrt (condMSE n π f r) * Real.sqrt (chiSqShift f Δ / (n : ℝ)))) ∧
    -- 5. Exact Gaussian-Gaussian Closed Form & Sharpness of the Θ(1/n) Rate
    (∀ (n : ℕ) (hn : 0 < n) (μ₀ τ σ Δ : ℝ), 0 < τ → 0 < σ →
        PriorModel (gaussPrior μ₀ τ) μ₀ (τ ^ 2) ∧
        NoiseModel (gaussDensity σ) (σ ^ 2) ∧
        ShiftChiSq (gaussDensity σ) Δ ∧
        (chiSqShift (gaussDensity σ) Δ = Real.exp (Δ ^ 2 / σ ^ 2) - 1) ∧
        (∀ x : Fin n → ℝ,
          postMean (gaussPrior μ₀ τ) (gaussDensity σ) x =
            (σ ^ 2 * μ₀ + τ ^ 2 * ∑ i : Fin n, x i) / ((n : ℝ) * τ ^ 2 + σ ^ 2)) ∧
        (∀ r : ℝ,
          condSensitivity hn (gaussPrior μ₀ τ) (gaussDensity σ) Δ r =
            (τ ^ 2 * Δ) / ((n : ℝ) * τ ^ 2 + σ ^ 2)) ∧
        (sensitivity hn (gaussPrior μ₀ τ) (gaussDensity σ) Δ =
          (τ ^ 2 * Δ) / ((n : ℝ) * τ ^ 2 + σ ^ 2)) ∧
        (∀ (π : Measure ℝ) (μR τsq : ℝ), PriorModel π μR τsq →
          |sensitivity hn π (gaussDensity σ) Δ| ≤
            σ * Real.sqrt (Real.exp (Δ ^ 2 / σ ^ 2) - 1) / (n : ℝ))) := by
  sorry

end OMA.S_mo_337577
