import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.Probability.Distributions.Gaussian.Multivariate

/-!
# Sharp leading constant for the multivariate Wasserstein CLT

Source: https://arxiv.org/abs/2305.14248v4 (Thomas Bonis, Corollary 1 and Eq. (5))
Credit: @OriRune

The discussion after (5) conjectures asymptotic optimality by analogy with
the equality in (4). This is expressed as a matching limiting leading constant.
-/

namespace OMA.S_arxiv_2305_14248

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal

abbrev Vec (d : ℕ) := EuclideanSpace ℝ (Fin d)

noncomputable def wasserstein {d : ℕ} (p : ℝ) (μ ν : Measure (Vec d)) : ℝ :=
  (sInf {a : ℝ≥0∞ | ∃ π : Measure (Vec d × Vec d),
    Measure.map Prod.fst π = μ ∧ Measure.map Prod.snd π = ν ∧
      a = eLpNorm (fun z : Vec d × Vec d => z.1 - z.2) (ENNReal.ofReal p) π}).toReal

/-- The law of the sum of `n` independent draws, divided by the square root of `n`. -/
noncomputable def normalizedSum {d : ℕ} (μ : Measure (Vec d)) (n : ℕ) : Measure (Vec d) :=
  Measure.map
    (fun x : Fin n → Vec d => (Real.sqrt (n : ℝ))⁻¹ • (∑ i : Fin n, x i))
    (Measure.pi fun _ : Fin n => μ)

noncomputable def thirdMoment {d : ℕ} (μ : Measure (Vec d)) (i j k : Fin d) : ℝ :=
  ∫ x, x.ofLp i * x.ofLp j * x.ofLp k ∂μ

/-- Contraction of the third moment against the matrix `zzᵀ - I`. -/
noncomputable def correction {d : ℕ} (μ : Measure (Vec d)) (z : Vec d) : Vec d :=
  WithLp.toLp 2 fun i =>
    ∑ j : Fin d, ∑ k : Fin d,
      thirdMoment μ i j k * (z.ofLp j * z.ofLp k - if j = k then 1 else 0)

theorem main :
    ∀ (d : ℕ) (p : ℝ), 0 < d → 2 ≤ p →
      ∀ (μ : Measure (Vec d)) [IsProbabilityMeasure μ],
        MemLp (fun x : Vec d => x) (ENNReal.ofReal (p + 2)) μ →
        (∫ x, x ∂μ) = 0 →
        (∀ i j : Fin d, (∫ x, x.ofLp i * x.ofLp j ∂μ) = if i = j then 1 else 0) →
        (∃ ν : Measure (Vec d), ν ≠ 0 ∧ ν ≪ volume ∧ ν ≤ μ) →
        (∃ i j k : Fin d, thirdMoment μ i j k ≠ 0) →
        let γ := stdGaussian (Vec d)
        Tendsto (fun n : ℕ => Real.sqrt (n : ℝ) * wasserstein p (normalizedSum μ n) γ)
          atTop (nhds ((eLpNorm (correction μ) (ENNReal.ofReal p) γ).toReal / 6)) := by
  sorry

end OMA.S_arxiv_2305_14248
