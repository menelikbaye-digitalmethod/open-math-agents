import Mathlib

namespace OMA.S_mo_315224

/-- MathOverflow 315224. For a trivial Hermitian line bundle, a reference unit
trivialization identifies the space of unit trivializations with the continuous
maps from the base to the unit circle. Gauge transformations act by pointwise
multiplication. A natural component must be fixed by every gauge transformation;
this condition is independent of the reference trivialization. -/
theorem main :
    ∀ (n : ℕ) (M : Type) [TopologicalSpace M] [T2Space M]
      [SecondCountableTopology M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M],
      ∃ t : C(M, Circle), ∀ g : C(M, Circle), g * t ∈ connectedComponent t := by
  sorry

end OMA.S_mo_315224
