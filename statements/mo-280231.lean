import Mathlib
/-! # For a mixed Hodge structure, what is the exact condition on the graded pieces?
https://mathoverflow.net/questions/280231

`V` is the complexification of the weight `n` graded piece, `c` its real conjugation, and `F` the induced filtration. `H p` denotes the summand of type `(p,n-p)`. -/
namespace OMA.S_mo_280231
theorem main : ∀ {V : Type*} [AddCommGroup V] [Module ℂ V] (n : ℤ)
    (c : V ≃ₛₗ[starRingEnd ℂ] V), Function.Involutive c →
    ∀ F : ℤ → Submodule ℂ V, Antitone F → (∃ a, F a = ⊤) → (∃ b, F b = ⊥) →
    ((∀ p, IsCompl (F p) ((F (n-p+1)).comap c.toLinearMap)) ↔
    ∃ H : ℤ → Submodule ℂ V, iSupIndep H ∧ (⨆ p, H p) = ⊤ ∧
      (∀ p, (H p).comap c.toLinearMap = H (n-p)) ∧
      ∀ p, F p = ⨆ i ≥ p, H i) := by sorry
end OMA.S_mo_280231
