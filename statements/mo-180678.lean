import Mathlib

namespace OMA.S_mo_180678

open MeasureTheory TopologicalSpace

theorem main : ∀ (X : Type*) [TopologicalSpace X] [PolishSpace X]
    [MeasurableSpace X] [BorelSpace X] (μ : Measure X) (n : ℕ),
    n = 1 ∨ SigmaFinite μ →
    letI := borel (Compacts X)
    ∃ ν : Measure (Compacts X), ∀ U : Set X, IsOpen U →
      ν {K : Compacts X | (K : Set X) ⊆ U} = μ U ^ n := by
  sorry

end OMA.S_mo_180678
