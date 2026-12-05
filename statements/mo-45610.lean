import Mathlib

/-!
The question asks for a categorical form of Schur's lemma. This file states the classical module
version it generalizes: a linear map between simple modules is either zero or bijective.

Source: https://mathoverflow.net/questions/45610
-/

namespace OMA.S_mo_45610

/-- Schur's lemma: a linear map between simple modules is bijective or zero. -/
theorem main : ∀ (R M N : Type) [Ring R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    [IsSimpleModule R M] [IsSimpleModule R N] (f : M →ₗ[R] N), Function.Bijective f ∨ f = 0 := by
  sorry

end OMA.S_mo_45610
