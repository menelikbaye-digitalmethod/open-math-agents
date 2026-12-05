import Mathlib

/-!
# Unitary equivalence to the transpose over a p-adic field

Source: https://mathoverflow.net/questions/195148

For a quadratic extension `E/F` of a p-adic field, the board asks whether every
`A ∈ GL₂(E)` has `Aᵀ = U A V` with `U U* = V V* = 1` and `U,V ∈ GL₂(E)`.
The author defines `*` as transpose followed by the nontrivial `F`-automorphism.
A p-adic field is a finite extension of `ℚ_[p]` for a prime `p`.
-/

namespace OMA.S_mo_195148

/-- Conjugate transpose for the chosen quadratic field automorphism. -/
def adjoint {F E : Type} [Field F] [Field E] [Algebra F E]
    (σ : E ≃ₐ[F] E) (A : Matrix (Fin 2) (Fin 2) E) : Matrix (Fin 2) (Fin 2) E :=
  (A.map σ).transpose

theorem main : ∀ (p : ℕ) [Fact p.Prime] (F E : Type) [Field F] [Field E]
    [Algebra ℚ_[p] F] [FiniteDimensional ℚ_[p] F] [Algebra F E] [FiniteDimensional F E],
    Module.finrank F E = 2 → ∀ (σ : E ≃ₐ[F] E), σ ≠ AlgEquiv.refl →
    ∀ A : Matrix (Fin 2) (Fin 2) E, IsUnit A →
      ∃ U V : Matrix (Fin 2) (Fin 2) E,
        IsUnit U ∧ U * adjoint σ U = 1 ∧ IsUnit V ∧ V * adjoint σ V = 1 ∧
        A.transpose = U * A * V := by
  sorry

end OMA.S_mo_195148
