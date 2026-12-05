import Mathlib

namespace OMA.S_mo_300842

/-- A countable product of standard Gaussian measures provides a probability measure
on real sequences whose every finite-dimensional marginal is the corresponding
product of normalized Gaussian-weighted Lebesgue measures.
https://mathoverflow.net/questions/300842 -/
theorem main : ∃ μ : MeasureTheory.Measure (ℕ → ℝ),
    MeasureTheory.IsProbabilityMeasure μ ∧
    ∀ I : Finset ℕ, μ.map I.restrict =
      MeasureTheory.Measure.pi (fun _ : I => ProbabilityTheory.gaussianReal 0 1) := by
  sorry

end OMA.S_mo_300842