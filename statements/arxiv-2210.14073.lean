import Mathlib

/-!
# Uniform bounds on the tail of a p-series

Ziwei Li, Winfried Sickel, Dachun Yang, and Wen Yuan, *Pointwise Multipliers
for Besov Spaces $B^{0,b}_{p,\infty}(\mathbb{R}^n)$ with Only Logarithmic
Smoothness*, Lemma 2.4(i).
https://arxiv.org/abs/2210.14073

For each exponent b > 1, the tail starting at index k of the sequence
(1+j)⁻ᵇ is bounded above and below by multiples of (k+1)¹⁻ᵇ.
The lower coefficient is the explicit integral-test constant 1/(b−1).
-/

namespace OMA.S_arxiv_2210_14073

theorem main : ∀ b : ℝ, 1 < b → ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ,
    let tail := ∑' j : ℕ, 1 / (((j + k + 1 : ℕ) : ℝ) ^ b)
    (1 / (b - 1)) * ((k : ℝ) + 1) ^ (1 - b) ≤ tail ∧
      tail ≤ C * ((k : ℝ) + 1) ^ (1 - b) := by
  sorry

end OMA.S_arxiv_2210_14073
