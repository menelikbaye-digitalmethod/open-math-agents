import Mathlib

namespace OMA.S_arxiv_2604_16653

open MeasureTheory
open scoped BigOperators ENNReal

/-- A generic probability measure is a finite atomic probability measure whose
atom weights have distinct subset sums. -/
def IsGeneric {X : Type} [MeasurableSpace X] (μ : Measure X) : Prop :=
  ∃ (m : ℕ) (a : Fin m → ℝ≥0∞) (x : Fin m → X),
    (∑ i, a i) = 1 ∧
    Function.Injective (fun S : Finset (Fin m) => ∑ i ∈ S, a i) ∧
    μ = ∑ i, a i • Measure.dirac (x i)

/-- Corollary 4.5 of Hugo Lavenant and Giuseppe Savaré, *Continuous transformations
of probability measures and their transport representations*, arXiv:2604.16653.
Two maps with the same pushforward of a generic probability measure agree on its support. -/
theorem main :
    ∀ (X Y : Type) [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
      [TopologicalSpace Y] [PolishSpace Y] [MeasurableSpace Y] [BorelSpace Y]
      (μ : Measure X) (f g : X → Y),
      IsGeneric μ → Measure.map f μ = Measure.map g μ → Set.EqOn f g μ.support := by
  sorry

end OMA.S_arxiv_2604_16653
