import Mathlib

open MeasureTheory

namespace OMA.S_arxiv_2210_06768

noncomputable def eulerGompertz : ℝ :=
  ∫ t in Set.Ioi (0 : ℝ), Real.exp (-t) / (t + 1)

/-- The irrationality problem for the Euler–Gompertz constant. -/
theorem main : Irrational eulerGompertz := by
  sorry

end OMA.S_arxiv_2210_06768
