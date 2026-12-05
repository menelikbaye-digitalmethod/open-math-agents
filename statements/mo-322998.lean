import Mathlib

/-!
The question asks how Schur's lemma fails for representations of topological groups. This file
states the algebraic Schur's lemma that does hold: every nonzero endomorphism of a simple module
is invertible (bijective).

Source: https://mathoverflow.net/questions/322998
-/

namespace OMA.S_mo_322998

/-- A nonzero endomorphism of a simple module is bijective. -/
theorem main : ∀ (R M : Type) [Ring R] [AddCommGroup M] [Module R M] [IsSimpleModule R M]
    (f : M →ₗ[R] M), f ≠ 0 → Function.Bijective f := by
  sorry

end OMA.S_mo_322998
