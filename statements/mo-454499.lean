import Mathlib

namespace OMA.S_mo_454499

/-- MathOverflow 454499, the normal Reed space problem. Normality includes
the separation axiom T1, as in the cited formulation of the question. -/
theorem main :
    ∀ (X : Type) [TopologicalSpace X] [T4Space X] [FirstCountableTopology X]
      (U : ℕ → Set X), (∀ n, IsOpen (U n)) →
      (∀ n, TopologicalSpace.MetrizableSpace (U n)) → (⋃ n, U n) = Set.univ → TopologicalSpace.MetrizableSpace X := by
  sorry

end OMA.S_mo_454499
