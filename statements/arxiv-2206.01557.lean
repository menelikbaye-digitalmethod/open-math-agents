import Mathlib

namespace OMA.S_arxiv_2206_01557

universe u

/-- The length-`k` segment of `w` starting at `i` occurs as a factor of `μ`. -/
def Occurs {A : Type u} (μ w : ℕ → A) (i k : ℕ) : Prop :=
  ∃ j : ℕ, ∀ t < k, w (i + t) = μ (j + t)

/-- Theorem 8 of Djamila Oudrar, Maurice Pouzet, and Imed Zaguia,
*Minimal prime ages, words and permutation graphs* (https://arxiv.org/abs/2206.01557),
for infinite words indexed by the natural numbers. If an infinite word has a positive
period `p`, every minimal forbidden factor has length at most `p`. A finite word of
length `n` is represented by the first `n` letters of `w`. -/
theorem main :
    ∀ (A : Type u) (μ w : ℕ → A) (p n : ℕ), 0 < p →
      (∀ i : ℕ, μ (i + p) = μ i) →
      ¬ Occurs μ w 0 n →
      (∀ i k : ℕ, i + k ≤ n → k < n → Occurs μ w i k) →
      n ≤ p := by
  sorry

end OMA.S_arxiv_2206_01557
