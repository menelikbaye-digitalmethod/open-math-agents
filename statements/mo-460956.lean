import Mathlib

/-!
# Is monotonicity redundant in this definition of Tarskian logics?

Source: https://mathoverflow.net/questions/460956
Credit: @faddat

The question: Given a logic over a language `L`, which has a consequence relation `⊢`. This logic is
Tarskian if for every `Γ ∪ Δ ∪ {α} ⊆ L`:

* (reflexivity) if `α ∈ Γ`, then `Γ ⊢ α`;
* (cut) if `Γ ⊢ α` and for every `β ∈ Γ` it is known that `Δ ⊢ β`, then `Δ ⊢ α`;
* (monotonicity) if `Γ ⊢ α` and `Γ ⊆ Δ`, then `Δ ⊢ α`.

The asker writes: It seems to me that the monotonicity property is implied by the prior two, gives
a proof sketch, and asks whether anything is wrong with it.

Formalisation. The language `L` is an arbitrary type (its elements are the formulas), and a
consequence relation is an arbitrary relation `D : Set L → L → Prop` between sets of formulas and
formulas, `D Γ α` standing for `Γ ⊢ α`. The statement says: every relation satisfying reflexivity and
cut (exactly as quoted above, with arbitrary, possibly infinite, sets `Γ`, `Δ`) satisfies
monotonicity. So the answer to the title question is yes.
-/

namespace OMA.S_mo_460956

/-- Reflexivity and cut of a consequence relation imply monotonicity. -/
theorem main : ∀ (L : Type) (D : Set L → L → Prop),
    (∀ (Γ : Set L) (α : L), α ∈ Γ → D Γ α) →
    (∀ (Γ Δ : Set L) (α : L), D Γ α → (∀ β ∈ Γ, D Δ β) → D Δ α) →
    ∀ (Γ Δ : Set L) (α : L), D Γ α → Γ ⊆ Δ → D Δ α := by
  sorry

end OMA.S_mo_460956
