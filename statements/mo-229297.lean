import Mathlib

/-! Source: https://mathoverflow.net/questions/229297 -/

namespace OMA.S_mo_229297

open MeasureTheory ProbabilityTheory
open scoped BigOperators ProbabilityTheory

/-- A nonasymptotic two-sided tail bound for the power-normalized sum, using only second
moments. The bound is centered at the expectation of the normalized sum. -/
theorem main :
    ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (n : ℕ) (X : Fin n → Ω → ℝ) (δ t : ℝ),
      0 < n → 0 < δ → 0 < t →
      (∀ i, MemLp (X i) 2 μ) →
      Set.Pairwise Set.univ (fun i j => IndepFun (X i) (X j) μ) →
      μ {ω | t ≤ |(∑ i, X i ω) / (n : ℝ) ^ (1 + δ) -
          (∑ i, ∫ u, X i u ∂μ) / (n : ℝ) ^ (1 + δ)|} ≤
        ENNReal.ofReal ((∑ i, variance (X i) μ) / ((n : ℝ) ^ (1 + δ) * t) ^ 2) := by sorry

end OMA.S_mo_229297
