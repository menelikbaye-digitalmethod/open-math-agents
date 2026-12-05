import Mathlib

/-!
# An alternating binomial identity for double polylogarithms

Ce Xu and Jianqiang Zhao, *Unramified Motivic Alternating Multiple Mixed Values*,
Equation (5.2) in the proof of Lemma 5.2.
https://arxiv.org/abs/2609.09917

The two alternating binomial sums have index pairs adding to 2 and to 2a,
respectively. In each sum the second index is written as the total minus
the first index, and w is 2a + 2b + 3.
-/

namespace OMA.S_arxiv_2609_09917

open Finset

theorem main : ∀ (a b : ℕ), 0 < a → 0 < b →
    (∑ k ∈ range 3,
      ((2 * b + k - 1).choose k : ℤ) * ((2 * a + (2 - k)).choose (2 - k) : ℤ) *
        (-1) ^ k * ((2 * a + 2 * b + 2).choose (2 * b + k - 1) : ℤ)) =
    (∑ k ∈ range (2 * a + 1),
      ((2 * b + k - 1).choose k : ℤ) * ((2 + (2 * a - k)).choose (2 * a - k) : ℤ) *
        (-1) ^ k * ((2 * a + 2 * b + 2).choose (2 * b + k - 1) : ℤ)) := by
  sorry

end OMA.S_arxiv_2609_09917
