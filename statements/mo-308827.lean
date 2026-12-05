import Mathlib
namespace OMA.S_mo_308827
/-- Title: Examples in which probabilistic heuristic reasoning fails
Source: https://mathoverflow.net/questions/308827
For positive n there are n positive squares among the first n²+1 integers.
Treating square hits as independent events with the corresponding probabilities
predicts infinitely many hits with probability one. The actual sequence has none. -/
theorem main :
    (∀ n : ℕ, 0 < n → ¬ ∃ k : ℕ, k ^ 2 = n ^ 2 + 1) ∧
    (¬ Summable (fun n : ℕ => (n : ℝ) / ((n : ℝ)^2 + 1))) ∧
    (∀ (Ω : Type) [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure μ]
      (s : ℕ → Set Ω),
      (∀ n, MeasurableSet (s n)) → ProbabilityTheory.iIndepSet s μ →
      (∀ n, μ (s n) = ENNReal.ofReal ((n : ℝ) / ((n : ℝ)^2 + 1))) →
      μ (Filter.limsup s Filter.atTop) = 1) := by sorry
end OMA.S_mo_308827
