import Mathlib

namespace OMA.S_arxiv_2107_07747

/-- Proposition 9.2 of Andrea Medini and Zoltán Vidnyánszky,
*Zero-dimensional σ-homogeneous spaces* (https://arxiv.org/abs/2107.07747).
An uncountable homogeneous second-countable space is crowded in its own
cardinality: every nonempty open subset has the cardinality of the space. -/
theorem main :
    ∀ (X : Type*) [TopologicalSpace X] [SecondCountableTopology X],
      Cardinal.aleph0 < Cardinal.mk X →
      (∀ x y : X, ∃ h : X ≃ₜ X, h x = y) →
      ∀ U : Set X, IsOpen U → U.Nonempty → Cardinal.mk U = Cardinal.mk X := by
  sorry

end OMA.S_arxiv_2107_07747
