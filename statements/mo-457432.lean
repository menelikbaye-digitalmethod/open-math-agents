import Mathlib

/-!
# When does the product of the marginals vanish on the joint law's null sets?

Source: https://mathoverflow.net/questions/457432.
Criterion without a joint density or discrete-support hypothesis: almost every conditional
law of the second coordinate must dominate the second marginal. This applies in particular
to every Euclidean Borel probability law of the question.
-/
namespace OMA.S_mo_457432

open MeasureTheory ProbabilityTheory

theorem main : ∀ {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    [StandardBorelSpace Y] [Nonempty Y] (μ : Measure (X × Y)) [IsProbabilityMeasure μ],
    (μ.fst.prod μ.snd ≪ μ) ↔ ∀ᵐ x ∂μ.fst, μ.snd ≪ μ.condKernel x := by
  sorry

end OMA.S_mo_457432
