import Mathlib

/-!
# Monotonicity under a linear penalty

Taejoo Ahn, Licong Lin, and Song Mei, *Near-optimal multiple testing in Bayesian
linear models with finite-sample FDR control*, Appendix B, Lemma 3.
https://arxiv.org/abs/2211.02778

For two real-valued functions on the sign cube, take a maximizer of the first
function minus a positive multiple of the second at each penalty. Increasing
the penalty weakly decreases the second function at the maximizer, including
when either maximizer is tied. Booleans encode the two signs.
-/

namespace OMA.S_arxiv_2211_02778

theorem main :
    ∀ (d : ℕ) (A B : (Fin d → Bool) → ℝ) (penalty₁ penalty₂ : ℝ),
      0 < penalty₁ → penalty₁ < penalty₂ → ∀ x₁ x₂ : Fin d → Bool,
      (∀ x, A x - penalty₁ * B x ≤ A x₁ - penalty₁ * B x₁) →
      (∀ x, A x - penalty₂ * B x ≤ A x₂ - penalty₂ * B x₂) → B x₂ ≤ B x₁ := by
  sorry

end OMA.S_arxiv_2211_02778
