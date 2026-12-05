import Mathlib

/-! Source: https://mathoverflow.net/questions/105711 -/

namespace OMA.S_mo_105711

open Matrix

/-- Determinant computation by two-sided Gaussian elimination works by reducing to a diagonal representative under determinant-one elementary transformations. The determinant is the unique function invariant under those transformations and equal to the product on diagonals. -/
theorem main : ∀ (K : Type*) [Field K] (n : ℕ),
  ∃! F : Matrix (Fin n) (Fin n) K → K,
    (∀ d : Fin n → K, F (diagonal d) = ∏ i, d i) ∧
    ∀ (t : TransvectionStruct (Fin n) K) (A : Matrix (Fin n) (Fin n) K),
      F (t.toMatrix * A) = F A ∧ F (A * t.toMatrix) = F A := by sorry

end OMA.S_mo_105711
