import Mathlib

/-!
The question asks for an explicit Borel set whose projection is not Borel. The classical theorem that
frames the answer is stated here: a continuous image of a Borel set in a Polish space, in particular
a projection, is an analytic (Suslin) set.

Source: https://mathoverflow.net/questions/372794
-/

namespace OMA.S_mo_372794

/-- Continuous images of Borel sets in Polish spaces are analytic. -/
theorem main : ∀ (X Y : Type) [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace Y] (s : Set X), MeasurableSet s → ∀ f : X → Y, Continuous f →
    MeasureTheory.AnalyticSet (f '' s) := by
  sorry

end OMA.S_mo_372794
