import Mathlib

/-!
# Narrow sectors for Brieskorn-Pham polynomials

Amanda Francis, Weiqiang He, and Yefeng Shen, *Semisimple FJRW theory of polynomials
with two variables*, the Brieskorn-Pham narrow rank in the table preceding Theorem 1.4.
https://arxiv.org/abs/2302.10129

For the degree d and the coprime weights w₁ and w₂ of a Brieskorn-Pham polynomial,
the narrow rank counts the indices m from 1 through d − 1 for which neither m w₁
nor m w₂ is divisible by d. The filter uses a zero-based index shifted by one.
-/

namespace OMA.S_arxiv_2302_10129

open Finset

theorem main : ∀ (δ w₁ w₂ : ℕ), 0 < δ → 0 < w₁ → 0 < w₂ → w₁.Coprime w₂ →
    (let d := δ * w₁ * w₂;
      ((range (d - 1)).filter fun m ↦ ¬(d ∣ (m + 1) * w₁) ∧ ¬(d ∣ (m + 1) * w₂)).card =
        d + 1 - w₁ - w₂) := by
  sorry

end OMA.S_arxiv_2302_10129
