import Mathlib

/-!
# A sufficient range condition for all Erdős–Gallai inequalities

Source: https://arxiv.org/abs/2405.12013

Péter L. Erdős, István Miklós, and Lajos Soukup, *Fully Graphic Degree
Sequences and P-stable Degree Sequences*, Theorem 3.1 (v2). The first
`n` entries of `d` form the sequence. The inequalities follow from the
entry bounds alone, so the statement applies in particular to the paper's
nonincreasing sequences of even degree sum.
-/

namespace OMA.S_arxiv_2405_12013

theorem main : ∀ (n : ℕ) (c₁ c₂ : ℤ) (d : ℕ → ℤ),
    0 ≤ c₂ → c₂ ≤ c₁ → c₁ < (n : ℤ) →
    (∀ i < n, c₂ ≤ d i ∧ d i ≤ c₁) →
    (c₁ - c₂ + 1) ^ 2 ≤ 4 * c₂ * ((n : ℤ) - c₁ - 1) →
    ∀ k : ℕ, 1 ≤ k → k ≤ n →
      (∑ i ∈ Finset.range k, d i) ≤
        (k : ℤ) * ((k : ℤ) - 1) +
          ∑ i ∈ Finset.range (n - k), min (d (k + i)) (k : ℤ) := by sorry

end OMA.S_arxiv_2405_12013
