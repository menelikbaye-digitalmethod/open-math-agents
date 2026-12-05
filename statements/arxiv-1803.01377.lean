import Mathlib

namespace OMA.S_arxiv_1803_01377

def Universal {A S : Type} [Semigroup S] (words : ℕ → FreeSemigroup A) : Prop :=
  ∀ values : ℕ → S, ∃ eval : FreeSemigroup A →ₙ* S, ∀ n, eval (words n) = values n

/-- Proposition 1.2 of J. Hyde, J. Jonušas, J. D. Mitchell, and Y. H. Péresse,
*Sets of universal sequences for the symmetric group and analogous semigroups*
(https://arxiv.org/abs/1803.01377). If one alphabet supports a universal
sequence for a semigroup, every countable alphabet can be translated into
it by a substitution that preserves and reflects universality. -/
theorem main :
    ∀ (S A : Type) [Semigroup S], (∃ words : ℕ → FreeSemigroup A, Universal (S := S) words) →
      ∀ (B : Type) [Countable B],
        ∃ translate : (ℕ → FreeSemigroup B) → (ℕ → FreeSemigroup A),
          ∀ words, Universal (S := S) words ↔ Universal (S := S) (translate words) := by
  sorry

end OMA.S_arxiv_1803_01377
