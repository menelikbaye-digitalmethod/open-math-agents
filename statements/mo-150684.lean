import Mathlib

namespace OMA.S_mo_150684

open MeasureTheory
open scoped ContDiff

/-- MathOverflow 150684, "How many ways do we have to prove that a mapping is open?"
https://mathoverflow.net/questions/150684

The asker's route to openness of a continuous map between Euclidean domains of the same
dimension is: impose regularity so that every fiber has zero one-dimensional Hausdorff
measure, `H¹(f⁻¹(y)) = 0` for all `y`, and then conclude (via Titus–Young) that `f` is open.
We state the claim that this fiber condition suffices, even for smooth maps of the plane:
a `C^∞` map `f : ℝ² → ℝ²` all of whose fibers are `H¹`-null is an open map. -/
theorem main : ∀ f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2),
    ContDiff ℝ ∞ f → (∀ y, μH[1] (f ⁻¹' {y}) = 0) → IsOpenMap f := by
  sorry

end OMA.S_mo_150684
