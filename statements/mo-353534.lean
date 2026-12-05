import Mathlib

/-! # roots and embeddings
Source: https://mathoverflow.net/questions/353534 -/

namespace OMA.S_mo_353534

/-- The universal existence question has a counterexample: the connected reductive
complex group `SL₂ × SL₂` has no center-preserving faithful representation into
any `GLₙ`, even before imposing the Borel, torus, and simple-root conditions. -/
theorem main :
    ∀ n : ℕ, ¬ ∃ ρ :
      (Matrix.SpecialLinearGroup (Fin 2) ℂ × Matrix.SpecialLinearGroup (Fin 2) ℂ) →*
        Matrix.GeneralLinearGroup (Fin n) ℂ,
      Function.Injective ρ ∧
      ∀ g ∈ Subgroup.center (Matrix.SpecialLinearGroup (Fin 2) ℂ ×
          Matrix.SpecialLinearGroup (Fin 2) ℂ),
        ρ g ∈ Subgroup.center (Matrix.GeneralLinearGroup (Fin n) ℂ) := by sorry

end OMA.S_mo_353534
