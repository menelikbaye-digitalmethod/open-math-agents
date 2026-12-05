import Mathlib

/-!
# Singular diagonal-product inequality

The sharp 1/4 inequality in Yair Lavi's 2018 Conjecture 6.
Source: https://arxiv.org/abs/1808.00016
Proof reference: Lavi, Corollary 1.2 and Section 6.1 of
https://arxiv.org/abs/2611.01763
-/

namespace OMA.S_arxiv_1808_00016

theorem main :
    ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) (σ : Equiv.Perm (Fin n)),
      (∀ i j, 0 ≤ A i j) → A.det = 0 →
      (∏ i, A i (σ i)) ≤
        (1 / 4 : ℝ) * min (∏ i, ∑ j, A i j) (∏ j, ∑ i, A i j) := by
  sorry

end OMA.S_arxiv_1808_00016
