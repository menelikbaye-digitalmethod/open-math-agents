import Mathlib

/-!
# Inverting the bound x ≤ M y log y

Source: https://arxiv.org/abs/2605.06845 (Nicola Bariletto, Dung Le, Alessandro Rinaldo and Nhat Ho,
Convergence Rates for Latent Mixing Measures in Infinite Homoscedastic Location-Scale Mixture
Models, Lemma 11, an auxiliary lemma of Appendix B, Auxiliary lemmas with proofs)

> Let $x, y, M > 0$ satisfy $x \leq M y \log y$ and $x \geq e^{1/M}$. Then $y \geq x/(M \log x)$.

What is stated: exactly the lemma, for real numbers `x, y, M`.

Conventions: `log` is the natural logarithm `Real.log` and `e^{1/M}` is `Real.exp (1 / M)`;
the hypothesis `x ≥ e^{1/M}` makes `M * Real.log x ≥ 1`, so the denominator is positive.
-/

namespace OMA.S_arxiv_2605_06845

theorem main :
    ∀ x y M : ℝ, 0 < x → 0 < y → 0 < M → x ≤ M * y * Real.log y →
      Real.exp (1 / M) ≤ x → x / (M * Real.log x) ≤ y := by
  sorry

end OMA.S_arxiv_2605_06845
