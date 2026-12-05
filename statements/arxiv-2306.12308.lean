import Mathlib

/-!
# A bounded likelihood-ratio entropy inequality

Zeyu Jia, Yury Polyanskiy, and Yihong Wu,
*Entropic characterization of optimal rates for learning Gaussian mixtures*, Lemma 15.
https://arxiv.org/abs/2306.12308

On the stated interval for the likelihood ratio, the scalar relative entropy
integrand is bounded by a multiple of the squared Hellinger integrand.
-/

namespace OMA.S_arxiv_2306_12308

theorem main : ∀ M t : ℝ, 1 ≤ M → 0 ≤ t →
    t ≤ Real.exp (8 * M ^ 2) →
    t * Real.log t - t + 1 ≤ 9 * M ^ 2 * (Real.sqrt t - 1) ^ 2 := by
  sorry

end OMA.S_arxiv_2306_12308
