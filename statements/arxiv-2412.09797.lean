import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.Group.Opposite

namespace OMA.S_arxiv_2412_09797

/-- Evaluation of a positive braid word in Artin generators. -/
def eval {G : Type} [Monoid G] (σ : ℕ → G) (w : List ℕ) : G := (w.map σ).prod

/-- The three outcomes in Lemma 3.3, expressed in the forward orientation. -/
def outcome (n : ℕ) (w : List ℕ) : Prop :=
  (∃ i, 1 ≤ i ∧ i ≤ 2 * n ∧ w = List.range' 1 i) ∨
  (∃ (pre post : List ℕ) (i : ℕ), 1 < i ∧ i ≤ 2 * n ∧
    w = pre ++ i :: i :: post) ∨
  (∃ pre post : List ℕ, w = pre ++ 1 :: post ∧ pre ≠ [] ∧ 1 ∉ pre ∧ 1 ∉ post)

/-- Lemma 3.3 in its universal Artin-relations form, including the reversed case. -/
theorem main : ∀ (G : Type) [Monoid G] (n : ℕ) (σ : ℕ → G),
    (∀ i j, 1 ≤ i → j ≤ 2 * n → i + 2 ≤ j → σ i * σ j = σ j * σ i) →
    (∀ i, 1 ≤ i → i + 1 ≤ 2 * n →
      σ i * σ (i + 1) * σ i = σ (i + 1) * σ i * σ (i + 1)) →
    1 ≤ 2 * n → ∀ tail : List ℕ, (∀ i ∈ tail, 1 < i ∧ i ≤ 2 * n) →
    (∃ w, (∀ i ∈ w, 1 ≤ i ∧ i ≤ 2 * n) ∧ w.length = tail.length + 1 ∧
      eval σ w = eval σ (1 :: tail) ∧ outcome n w) ∧
    (∃ w, (∀ i ∈ w, 1 ≤ i ∧ i ≤ 2 * n) ∧ w.length = tail.length + 1 ∧
      eval σ w = eval σ (tail ++ [1]) ∧ outcome n w.reverse) := by
  sorry

end OMA.S_arxiv_2412_09797
