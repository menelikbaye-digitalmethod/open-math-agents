import Mathlib

namespace OMA.S_mo_153627

/-- The graph of an integer polynomial on natural inputs has an explicit
    Diophantine description requiring no existential dummy variables. This
    answers the polynomial subclass mentioned in the question, not the more
    general complexity-class characterization.
    Source: https://mathoverflow.net/questions/153627
    Formalization: AI-generated with Codex, submitted by @Genbox. -/
theorem main : ∀ {α : Type} (p : Poly α),
    ∃ q : Poly (Option α),
      (∀ v : Option α → ℕ, p (v ∘ some) = (v none : ℤ) ↔ q v = 0) ∧
      Dioph {v : Option α → ℕ | p (v ∘ some) = (v none : ℤ)} := by
  sorry

end OMA.S_mo_153627
