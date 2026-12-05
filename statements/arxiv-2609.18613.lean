import Mathlib

/-!
# A determinant lower bound for the monomial-curve linearization

Kangwei Li and Yunan Zeng, *Curved commutators in higher dimensions*,
the determinant lower bound in the proof of Lemma 2.2, page 4.
https://arxiv.org/abs/2609.18613

The three linearization sites form a geometric progression with ratio N and
initial site a, which is A times the length of I in the paper. For sufficiently
large N depending only on the two exponents, the determinant is at least nine
tenths of its diagonal term, uniformly for all positive initial sites.
-/

namespace OMA.S_arxiv_2609_18613

noncomputable def linearization (β₁ β₂ a₁ a₂ a₃ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1, 1, 1;
    β₁ * a₁ ^ (β₁ - 1), β₁ * a₂ ^ (β₁ - 1), β₁ * a₃ ^ (β₁ - 1);
    β₂ * a₁ ^ (β₂ - 1), β₂ * a₂ ^ (β₂ - 1), β₂ * a₃ ^ (β₂ - 1)]

theorem main :
    ∀ β₁ β₂ : ℝ, 1 < β₁ → β₁ < β₂ →
    ∃ N₀ : ℝ, 1 ≤ N₀ ∧ ∀ N : ℝ, N₀ ≤ N → ∀ a : ℝ, 0 < a →
      (9 / 10 : ℝ) * (β₁ * β₂ * (N * a) ^ (β₁ - 1) * (N * N * a) ^ (β₂ - 1)) ≤
        (linearization β₁ β₂ a (N * a) (N * N * a)).det := by
  sorry

end OMA.S_arxiv_2609_18613
