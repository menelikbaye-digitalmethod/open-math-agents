import Mathlib

namespace OMA.S_mo_140278

open MeasureTheory ProbabilityTheory

/--
The intersection of all measurable linear subspaces of full Gaussian measure equals the
Cameron-Martin space of elements `h : W` such that `f ↦ f h` is `L^2(ν)`-bounded on `W*`.
-/
theorem main : ∀ {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
    [SecondCountableTopology W] [MeasurableSpace W] [BorelSpace W]
    (ν : Measure W) [IsGaussian ν], (∫ x, x ∂ν) = 0 →
    (⋂ L ∈ {L : Submodule ℝ W | MeasurableSet (L : Set W) ∧ ν (L : Set W) = 1},
        (L : Set W)) =
      {h : W | ∃ C : ℝ, ∀ f : StrongDual ℝ W, (f h) ^ 2 ≤ C * ∫ x, (f x) ^ 2 ∂ν} := by
  sorry

end OMA.S_mo_140278
