import Mathlib

/-!
# A Bernstein bound with a variance estimate from observations

Source: https://mathoverflow.net/questions/441409

Use independent auxiliary draws, with the same second moment as the
corresponding summand, to estimate the variance of a sum of independent
mean-zero random variables. Adding a Hoeffding confidence margin gives a
sample-dependent Bernstein bound. The theorem takes the ordinary
Bernstein bound from the question as an input and bounds the probability
that its data-dependent replacement falls below the true tail probability.
-/

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace OMA.S_mo_441409

noncomputable def bernsteinBound (K t v : ℝ) : ℝ :=
  2 * Real.exp (-(t ^ 2 / 2) / (v + K * t / 3))

noncomputable def empirical {D : Type*} {n m : ℕ}
    (Y : Fin n × Fin m → D → ℝ) (d : D) : ℝ :=
  (∑ j, (Y j d) ^ 2) / (m : ℝ)

theorem main : ∀ {Ω D : Type*} [MeasurableSpace Ω] [MeasurableSpace D]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (ν : Measure D) [IsProbabilityMeasure ν]
    (n m : ℕ) (K t η : ℝ), 0 < m → 0 < K → 0 < t → 0 < η →
    ∀ (X : Fin n → Ω → ℝ) (Y : Fin n × Fin m → D → ℝ),
      (∀ j, Measurable (Y j)) →
      iIndepFun Y ν →
      (∀ j d, |Y j d| ≤ K) →
      (∀ j, (∫ d, (Y j d) ^ 2 ∂ν) = ∫ ω, (X j.1 ω) ^ 2 ∂μ) →
      let v := ∑ i, ∫ ω, (X i ω) ^ 2 ∂μ
      let p := μ.real {ω | t ≤ |∑ i, X i ω|}
      p ≤ bernsteinBound K t v →
      ν.real {d | bernsteinBound K t (empirical Y d + η) < p} ≤
        Real.exp (-((m : ℝ) * η) ^ 2 / (2 * (n : ℝ) * (m : ℝ) * (K ^ 2 / 2) ^ 2)) := by
  sorry

end OMA.S_mo_441409
