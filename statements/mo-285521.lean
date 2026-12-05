import Mathlib

/-! Source: https://mathoverflow.net/questions/285521 -/

namespace OMA.S_mo_285521

/-- A family of unary predicates, one per symbol, with precisely one true at each vertex. -/
def Unary (V A : Type) := {P : A → Set V // ∀ v, ∃! s, v ∈ P s}

theorem main : ∀ (V A : Type), ∃ e : (V → A) ≃ Unary V A,
    (∀ x s v, v ∈ (e x).val s ↔ x v = s) ∧
    ∀ (σ : Equiv.Perm V) (x y : V → A),
      (∀ s, (e y).val s = σ '' (e x).val s) ↔ y = x ∘ σ.symm := by sorry

end OMA.S_mo_285521
