import Mathlib

/-!
# Comparing the integer parts of partial sums of resampling weights

Source: https://arxiv.org/abs/2308.02186, Lemma 5.1 (Roberta Flenghi and Benjamin Jourdain,
"Central limit theorem for the stratified resampling mechanism")

Let w_1, ..., w_M be positive weights with w_1 + ... + w_M = M (the normalised weights of the
paper). For 0 ≤ i ≤ M put S_i = w_1 + ... + w_i, let u_i be the fractional part of S_i and
μ_i = ⌊S_i⌋ + 1, so that u_0 = 0 and μ_0 = 1. Then for 1 ≤ p < l ≤ M:

* μ_p < μ_l if and only if w_{p+1} + ... + w_l ≥ 1 - u_p;
* μ_p = μ_l if and only if w_{p+1} + ... + w_l < 1 - u_p;
* μ_p = μ_l if and only if u_l = u_p + w_{p+1} + ... + w_l.

Modelling notes: the weights are a function w : ℕ → ℝ of which only the values at 1, ..., M
matter; partial sums are Finset sums over `Finset.Icc 1 i`, and the block w_{p+1} + ... + w_l is
the sum over `Finset.Ioc p l`. This is the deterministic lemma of Section 5 of the paper, used in
the proof of its central limit theorem; the limit theorem itself is not what is stated here.
-/

namespace OMA.S_arxiv_2308_02186

/-- The partial sum S_i = w_1 + ... + w_i. -/
noncomputable def partialSum (w : ℕ → ℝ) (i : ℕ) : ℝ := ∑ j ∈ Finset.Icc 1 i, w j

/-- u_i, the fractional part of w_1 + ... + w_i. -/
noncomputable def u (w : ℕ → ℝ) (i : ℕ) : ℝ := Int.fract (partialSum w i)

/-- μ_i, the integer part of w_1 + ... + w_i plus one. -/
noncomputable def μ (w : ℕ → ℝ) (i : ℕ) : ℤ := ⌊partialSum w i⌋ + 1

theorem main : ∀ (M : ℕ) (w : ℕ → ℝ), (∀ i ∈ Finset.Icc 1 M, 0 < w i) →
    ∑ i ∈ Finset.Icc 1 M, w i = M → ∀ p l : ℕ, 1 ≤ p → p < l → l ≤ M →
    (μ w p < μ w l ↔ 1 - u w p ≤ ∑ i ∈ Finset.Ioc p l, w i) ∧
    (μ w p = μ w l ↔ ∑ i ∈ Finset.Ioc p l, w i < 1 - u w p) ∧
    (μ w p = μ w l ↔ u w l = u w p + ∑ i ∈ Finset.Ioc p l, w i) := by
  sorry

end OMA.S_arxiv_2308_02186
