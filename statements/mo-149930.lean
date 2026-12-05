import Mathlib

/-!
# Compactness of continuous martingale laws with fixed marginals

MathOverflow 149930 by CodeGolf (CC BY-SA 3.0).
Source: https://mathoverflow.net/questions/149930

The path space is the space of real continuous functions on [0,1] with
the uniform topology and its Borel sigma algebra. Each path law is a
probability measure. The author specifies weak convergence in the
comments. The filtration is the natural filtration of the coordinate
process. We state the counterexample alternative asked for in the source.
-/

namespace OMA.S_mo_149930
open MeasureTheory

abbrev Path := C(unitInterval, ℝ)

noncomputable instance pathMeasurable : MeasurableSpace Path := borel Path
instance pathBorel : BorelSpace Path := ⟨rfl⟩

/-- The canonical process on continuous paths. -/
def coord (t : unitInterval) (w : Path) : ℝ := w t

/-- All probability laws for which the coordinate process is a martingale
and has the prescribed one-dimensional marginal at every time. -/
def laws (μ : unitInterval → ProbabilityMeasure ℝ) : Set (ProbabilityMeasure Path) :=
  {P | Martingale coord (Filtration.natural coord (fun t => (continuous_eval_const t : Continuous (coord t)).stronglyMeasurable)) P.toMeasure ∧
    ∀ t, P.toMeasure.map (coord t) = (μ t).toMeasure}

/-- Some prescribed family of marginals has a nonempty, noncompact set
of continuous martingale laws in the topology of weak convergence. -/
theorem main :
    ∃ μ : unitInterval → ProbabilityMeasure ℝ, (laws μ).Nonempty ∧ ¬ IsCompact (laws μ) := by
  sorry

end OMA.S_mo_149930
