import Mathlib

/-! Source: https://mathoverflow.net/questions/477574 -/

namespace OMA.S_mo_477574

open MeasureTheory ProbabilityTheory
open scoped ENNReal

/-- Degree of a specified vertex in a graph on four labeled vertices. -/
noncomputable def graphDegree (G : SimpleGraph (Fin 4)) (v : Fin 4) : ℕ :=
  Nat.card (G.neighborSet v)

/-- A random graph can have mean degree one and a degree law differing from the matching Poisson law by more than one half at a single degree. -/
theorem main : ∃ P : PMF (SimpleGraph (Fin 4)),
    (∃ G H, G ≠ H ∧ G ∈ P.support ∧ H ∈ P.support) ∧
    ∀ v, P.map (graphDegree · v) = PMF.pure 1 ∧
      poissonMeasure 1 {1} + (1 / 2 : ℝ≥0∞) < (P.map (graphDegree · v)) 1 := by sorry

end OMA.S_mo_477574
