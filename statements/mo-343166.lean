import Mathlib

/-!
# Zero maximum transport cost on the unit interval

Source: https://mathoverflow.net/questions/343166
Credit: @harryxo

In the unit-interval example, the author conjectures that the maximum self-coupling
cost for distance is zero exactly when the measure is a point mass.

Formalization notes:
* The space is the closed unit interval with its Borel measurable structure.
  A self-coupling is a measure on its square whose two pushforward marginals
  are the given probability measure. The marginal identities imply the coupling
  has total mass one.
* The cost is the supremum over these couplings, as in the source's dual
  formulation. Vanishing of the supremum is equivalent to every coupling
  having zero cost, since all costs are nonnegative.
* The distance is integrated as a nonnegative function. On the unit interval
  it is bounded by one, so this represents the usual real expected distance.
  Point masses are Dirac measures.
-/

namespace OMA.S_mo_343166

open MeasureTheory
open scoped ENNReal

noncomputable def maximalSelfCost (μ : Measure unitInterval) : ℝ≥0∞ :=
  ⨆ π : {π : Measure (unitInterval × unitInterval) //
      π.map Prod.fst = μ ∧ π.map Prod.snd = μ},
    ∫⁻ p, edist p.1 p.2 ∂π.1

theorem main :
    ∀ (μ : Measure unitInterval) [IsProbabilityMeasure μ],
      maximalSelfCost μ = 0 ↔ ∃ x : unitInterval, μ = Measure.dirac x := by
  sorry

end OMA.S_mo_343166
