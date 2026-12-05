import Mathlib

/-!
# Embeddings of number fields into the complex or algebraic p-adic numbers

Source: https://mathoverflow.net/questions/309273

For any characteristic-zero algebraically closed target, the embeddings of
its algebraic closure form a torsor for the automorphism group of that
closure. The possible values at an algebraic element are precisely its
conjugates in the target, which describes how the choice changes the image.
-/

namespace OMA.S_mo_309273

theorem main : ∀ {F Ω : Type*} [Field F] [NumberField F] [Field Ω] [CharZero Ω]
    [IsAlgClosed Ω],
    Nonempty (AlgebraicClosure F →ₐ[ℚ] Ω) ∧
    (∀ f g : AlgebraicClosure F →ₐ[ℚ] Ω,
      ∃! σ : AlgebraicClosure F ≃ₐ[ℚ] AlgebraicClosure F, f.comp σ.toAlgHom = g) ∧
    (∀ x : AlgebraicClosure F,
      Set.range (fun f : AlgebraicClosure F →ₐ[ℚ] Ω => f x) =
        (minpoly ℚ x).rootSet Ω) := by
  sorry

end OMA.S_mo_309273
