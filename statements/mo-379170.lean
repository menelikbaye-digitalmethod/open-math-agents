import Mathlib

/-!
The question asks for the expected volume of a random tetrahedron inscribed in the unit sphere. This
file states the classical formula such expectations are normalized against: in an n-dimensional real
inner product space the ball of radius r has volume rⁿ · π^(n/2) / Γ(n/2 + 1).

Source: https://mathoverflow.net/questions/379170
-/

namespace OMA.S_mo_379170

open MeasureTheory

/-- The volume of a Euclidean ball. -/
theorem main : ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [Nontrivial E] (x : E) (r : ℝ),
    volume (Metric.ball x r) = ENNReal.ofReal r ^ Module.finrank ℝ E *
      ENNReal.ofReal (Real.sqrt Real.pi ^ Module.finrank ℝ E / Real.Gamma (Module.finrank ℝ E / 2 + 1)) := by
  sorry

end OMA.S_mo_379170
