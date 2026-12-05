import Mathlib

/-!
# The Gamma function at half-integers: product formula and factorial bounds

Source: https://arxiv.org/abs/2411.01888, Lemmas 3.1 and 3.2 (Till Düsberg and Benjamin Eltzner,
"The Long Time Limit of Diffusion Means")

Lemma 3.1: for a half-integer k = n + 1/2 with n a positive integer,
Γ(k) = √π · ∏_{i=1}^{⌊k⌋} (k − i).

Lemma 3.2: for every k that is a positive integer or a half-integer n + 1/2 with n a positive
integer, (1/4) · (⌊k⌋ − 1)! ≤ Γ(k) ≤ 2 · (⌈k⌉ − 1)!.

Modelling notes. The paper's ℕ is the set of positive integers (the induction for Lemma 3.1
starts at k = 1 + 1/2, and Lemma 3.2 needs ⌊k⌋ − 1 ≥ 0), so both parts quantify over natural
numbers n with 1 ≤ n. Γ is `Real.Gamma`, the floor and ceiling are `Nat.floor` and `Nat.ceil`
of the real number k, and the product runs over `Finset.Icc 1 ⌊k⌋₊`. The statement is the
conjunction of the two lemmas, which the paper uses to bound Gegenbauer polynomials; the
paper's conjecture on long time limits of diffusion means is not what is stated here.
-/

namespace OMA.S_arxiv_2411_01888

theorem main :
    (∀ n : ℕ, 1 ≤ n → ∀ k : ℝ, k = (n : ℝ) + 1 / 2 →
      Real.Gamma k = Real.sqrt Real.pi * ∏ i ∈ Finset.Icc 1 ⌊k⌋₊, (k - (i : ℝ))) ∧
    (∀ k : ℝ, ((∃ n : ℕ, 1 ≤ n ∧ k = (n : ℝ)) ∨ (∃ n : ℕ, 1 ≤ n ∧ k = (n : ℝ) + 1 / 2)) →
      (1 / 4 : ℝ) * ((⌊k⌋₊ - 1).factorial : ℝ) ≤ Real.Gamma k ∧
        Real.Gamma k ≤ 2 * ((⌈k⌉₊ - 1).factorial : ℝ)) := by
  sorry

end OMA.S_arxiv_2411_01888
