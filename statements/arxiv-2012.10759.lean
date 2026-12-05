import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases

namespace OMA.S_arxiv_2012_10759

open scoped BigOperators

noncomputable def halfAngle (n j : ℕ) : ℝ := Real.pi * j / n

noncomputable def chord (n j : ℕ) : ℝ := 2 * Real.sin (halfAngle n j)

noncomputable def delay (n k j : ℕ) : ℝ := 2 * k * halfAngle n j

noncomputable def verticalDifference (n k j : ℕ) (t : ℝ) : ℝ :=
  Real.sin t - Real.sin (t + delay n k j)

noncomputable def numerator (n k j : ℕ) (t a : ℝ) (i : Fin 3) : ℝ :=
  if i = 0 then 1 - Real.cos (2 * halfAngle n j)
  else if i = 1 then -Real.sin (2 * halfAngle n j)
  else a * verticalDifference n k j t

noncomputable def verticalForce (n k : ℕ) (t a : ℝ) (i : Fin 3) : ℝ :=
  ∑ j ∈ Finset.Ico 1 n, numerator n k j t a i /
    Real.sqrt (chord n j ^ 2 + (a * verticalDifference n k j t) ^ 2) ^ 3

noncomputable def sk (n k : ℕ) : ℝ :=
  (1 / 4) * ∑ j ∈ Finset.Ico 1 n,
    Real.sin (k * halfAngle n j) ^ 2 / Real.sin (halfAngle n j) ^ 3

/-- Calleja, García-Azpeitia, Lessard and Mireles James, Lemma 1.
The force is evaluated at the regular polygon plus a vertical sine perturbation of
amplitude a. Its derivative in a at zero is sk times the vertical sine mode. -/
theorem main : ∀ (n k : ℕ) (t : ℝ) (i : Fin 3), 2 ≤ n →
    HasDerivAt (fun a => verticalForce n k t a i)
      (if i = 2 then sk n k * Real.sin t else 0) 0 := by sorry

end OMA.S_arxiv_2012_10759
