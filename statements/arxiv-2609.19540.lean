import Mathlib

/-!
# Weighted Kraft inequality for the peeling-sequence prefix tree

Dániel Gábor Simon, *Peeling sequences: a directional method for the
three-block construction*, Section 4, equations (9)–(10).
https://arxiv.org/abs/2609.19540

A node's outgoing weights sum to at most one. The sum over complete
sequences of the products of the weights on their paths is at most one.
We allow a terminal payoff bounded by C, getting the scaled form used
in the paper to bound a sum of local peeling factors. A missing
continuation is encoded by an edge of weight zero.
-/

namespace OMA.S_arxiv_2609_19540

def pathTotal {A : Type} [Fintype A] (ρ : List A → A → ℚ) (payoff : List A → ℚ) :
    ℕ → List A → ℚ
  | 0, path => payoff path
  | n + 1, path => ∑ i : A, ρ path i * pathTotal ρ payoff n (path ++ [i])

theorem main : ∀ (A : Type) [Fintype A], ∀ (ρ : List A → A → ℚ)
    (payoff : List A → ℚ) (C : ℚ),
    0 ≤ C → (∀ path i, 0 ≤ ρ path i) → (∀ path, (∑ i : A, ρ path i) ≤ 1) →
    (∀ path, 0 ≤ payoff path ∧ payoff path ≤ C) →
    ∀ n path, 0 ≤ pathTotal ρ payoff n path ∧ pathTotal ρ payoff n path ≤ C := by
  sorry

end OMA.S_arxiv_2609_19540
