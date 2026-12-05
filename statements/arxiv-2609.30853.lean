import Mathlib

/-! # Quadratic recurrence and geometric decay
Source: https://arxiv.org/abs/2609.30853, proof of Lemma 6.4.
Author: Zhao Song.
The displayed geometric decay of the nonnegative centrality sequence follows
from its quadratic recurrence and the stated initial bound. This does not
include the existence or convergence of the Newton iterates.
-/
namespace OMA.S_arxiv_2609_30853

theorem main : ∀ (e : ℕ → ℝ),
    (∀ n, 0 ≤ e n) → e 0 ≤ (2 : ℝ)^(-20 : ℤ) →
    (∀ n, e (n + 1) ≤ 4 * (e n)^2) →
    ∀ n, e n ≤ (1 / 2 : ℝ)^n * e 0 := by
  sorry

end OMA.S_arxiv_2609_30853