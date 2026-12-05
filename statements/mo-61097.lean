import Mathlib

/-! Original question: https://mathoverflow.net/questions/61097 -/
namespace OMA.S_mo_61097

/-- For a polynomial local ring embedded in its rational function field,
setwise preservation is the precise restriction criterion. -/

theorem main : ∀ (k F : Type) [Field k] [Field F] [Algebra k F] (B : Subalgebra k F) [IsFractionRing B F],
  (∀ σ : F ≃ₐ[k] F, B.map σ.toAlgHom = B ↔ ∃! e : B ≃ₐ[k] B, ∀ b : B, (e b : F) = σ (b : F)) ∧
  (∀ e : B ≃ₐ[k] B, ∃ σ : F ≃ₐ[k] F, ∀ b : B, (e b : F) = σ (b : F)) := by
  sorry

end OMA.S_mo_61097
