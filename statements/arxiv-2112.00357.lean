import Mathlib

namespace OMA.S_arxiv_2112_00357

def NF {L : Type} (derives : Set L → L → Prop) : Prop :=
  ∃ a, ∀ b, ¬ ∀ c, derives {a, b} c

def NFF {L : Type} (derives : Set L → L → Prop) (fusion : L → L → L) : Prop :=
  ∃ a, ∀ b, ¬ ∀ c, derives {fusion a b} c

/-- Theorem 3.4 of Sankha S. Basu and Sayantan Roy, *Negation-Free Definitions of
Paraconsistency* (https://arxiv.org/abs/2112.00357). Fusion introduction and
elimination identify the two negation-free notions of paraconsistency.
With elimination, the fusion notion also implies paraconsistency relative
to any negation operator or any falsity constant in the language. -/
theorem main :
    ∀ (L : Type) (derives : Set L → L → Prop) (fusion : L → L → L),
      (∀ Γ a, a ∈ Γ → derives Γ a) →
      (∀ Γ Δ a, Γ ⊆ Δ → derives Γ a → derives Δ a) →
      (∀ Γ Δ, (∀ a ∈ Δ, derives Γ a) → ∀ c, derives Δ c → derives Γ c) →
      (∀ a b, derives {fusion a b} (fusion b a)) →
      let elim := ∀ a b, derives {fusion a b} a ∧ derives {fusion a b} b
      ((∀ a b, derives {a, b} (fusion a b)) → elim →
        (NF derives ↔ NFF derives fusion)) ∧
      (elim → NFF derives fusion →
        (∀ neg : L → L, ∃ a, ¬ ∀ c, derives {a, neg a} c) ∧
        (∀ bottom : L, ¬ ∀ c, derives {bottom} c)) := by
  sorry

end OMA.S_arxiv_2112_00357
