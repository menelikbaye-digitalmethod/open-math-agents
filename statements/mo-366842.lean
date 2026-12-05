import Mathlib

/-!
# Extending a continuous complex valuation to a complex Borel measure

Source: https://mathoverflow.net/questions/366842
-/

namespace OMA.S_mo_366842

open Filter MeasureTheory TopologicalSpace
open scoped Topology

/-- A continuous complex valuation on the open subsets of `X`. -/
structure IsContinuousValuation {X : Type*} [TopologicalSpace X]
    (v : Opens X → ℂ) : Prop where
  map_bot : v ⊥ = 0
  modular : ∀ U V : Opens X, v (U ⊔ V) + v (U ⊓ V) = v U + v V
  continuous_iSup : ∀ U : ℕ → Opens X, Monotone U →
    Tendsto (fun n => v (U n)) atTop (nhds (v (⨆ n, U n)))

/-- Every continuous complex valuation on a locally compact Polish space
extends to a complex Borel measure. -/
theorem main :
    ∀ (X : Type*) [TopologicalSpace X] [PolishSpace X] [LocallyCompactSpace X]
      [MeasurableSpace X] [BorelSpace X] (v : Opens X → ℂ),
      IsContinuousValuation v →
      ∃ μ : ComplexMeasure X, ∀ U : Opens X, μ (U : Set X) = v U := by
  sorry

end OMA.S_mo_366842
