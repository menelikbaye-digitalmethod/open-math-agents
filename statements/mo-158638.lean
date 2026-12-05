import Mathlib.Probability.CentralLimitTheorem

/-!
# Asymptotic normality of the sample lag-1 autocorrelation for i.i.d. random variables

Source: https://mathoverflow.net/questions/158638

Given an i.i.d. sequence `X : ℕ → Ω → ℝ` with finite nonzero variance, let
`m_n = (n + 1)⁻¹ * ∑ t ∈ Finset.range (n + 1), X t` be the sample mean and
`rhoHat n = (∑ t ∈ Finset.Icc 1 n, (X t - m_n) * (X (t - 1) - m_n)) /
  (∑ t ∈ Finset.Icc 1 n, (X (t - 1) - m_n) ^ 2)` be the sample lag-1 autocorrelation.
Then `√n * rhoHat n` converges in distribution to a standard normal random variable.
-/

namespace OMA.S_mo_158638

open MeasureTheory ProbabilityTheory Filter

/-- Sample lag-1 autocorrelation of `X 0, ..., X n`. -/
noncomputable def lag1Autocorr {Ω : Type*} (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  let m := ((n : ℝ) + 1)⁻¹ * ∑ t ∈ Finset.range (n + 1), X t ω
  (∑ t ∈ Finset.Icc 1 n, (X t ω - m) * (X (t - 1) ω - m)) /
    (∑ t ∈ Finset.Icc 1 n, (X (t - 1) ω - m) ^ 2)

/-- For an i.i.d. sequence `X` with finite nonzero variance, `√n * lag1Autocorr X n`
converges in distribution to the standard normal distribution `gaussianReal 0 1`. -/
theorem main :
    ∀ {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
      {P : Measure Ω} {P' : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure P']
      (X : ℕ → Ω → ℝ) (Y : Ω' → ℝ),
      HasLaw Y (gaussianReal 0 1) P' →
      MemLp (X 0) 2 P →
      Var[X 0; P] ≠ 0 →
      iIndepFun X P →
      (∀ i, IdentDistrib (X i) (X 0) P P) →
      TendstoInDistribution (fun (n : ℕ) ω => √(n : ℝ) * lag1Autocorr X n ω) atTop Y
        (fun _ => P) P' := by
  sorry

end OMA.S_mo_158638
