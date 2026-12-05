import Mathlib

/-!
# Existence theorem for symmetric nondegenerate forms over a ring

Source: https://mathoverflow.net/questions/372590
Credit: @marcusbuffett
-/

namespace OMA.S_mo_372590

open scoped BigOperators

open scoped TensorProduct

/-- For an invertible module, equivalently a projective line module, the
criterion is that its tensor square be trivial. Nondegeneracy means that
the bilinear form induces an isomorphism with the module dual. -/
theorem main : ∀ (R M : Type*) [CommRing R] [AddCommGroup M] [Module R M]
    [Module.Invertible R M],
    (∃ B : M →ₗ[R] M →ₗ[R] R, (∀ x y, B x y = B y x) ∧ Function.Bijective B) ↔
      Nonempty (M ⊗[R] M ≃ₗ[R] R) := by
  sorry

end OMA.S_mo_372590
