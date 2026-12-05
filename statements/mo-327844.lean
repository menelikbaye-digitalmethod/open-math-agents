import Mathlib

/-!
The question asks about the space of algebraic closures of ℚ. This file states the classical facts
it starts from: the standard construction `AlgebraicClosure ℚ` is algebraically closed, and any two
algebraic closures of ℚ are isomorphic over ℚ.

Source: https://mathoverflow.net/questions/327844
-/

namespace OMA.S_mo_327844

/-- ℚ has an algebraically closed algebraic closure, unique up to ℚ-isomorphism. -/
theorem main : IsAlgClosed (AlgebraicClosure ℚ) ∧
    ∀ (L M : Type) [Field L] [Field M] [Algebra ℚ L] [Algebra ℚ M],
      IsAlgClosure ℚ L → IsAlgClosure ℚ M → Nonempty (L ≃ₐ[ℚ] M) := by
  sorry

end OMA.S_mo_327844
