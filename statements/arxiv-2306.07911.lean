import Mathlib

/-!
# Leaf attachment factor for planted binary trees

Guillaume Chapuy, *On the edge-density of the Brownian co-graphon and
common ancestors of pairs in the CRT*, Section 3, leaf-attachment formula
for F(k₁,k₃) preceding equation (6).
https://arxiv.org/abs/2306.07911

Starting with a planted plane binary tree with 2k₁ leaves, each successive
labelled leaf can be attached on either side of any edge. The product of
the resulting choices is the ratio of the two labelled tree counts.
For an empty initial tree with at least one attachment, the count is
the numerator alone.
-/

namespace OMA.S_arxiv_2306_07911

open Nat

def attachmentCount (k m : ℕ) : ℕ :=
  if k = 0 then m ! * catalan (m - 1)
  else ∏ i ∈ Finset.range m, 2 * (4 * k - 1 + 2 * i)

theorem main : ∀ k m : ℕ, 0 < k + m →
    attachmentCount k m =
      ((4 * k + 2 * m - 3)‼ * 2 ^ (2 * k + m - 1)) /
        ((2 * k)! * catalan (2 * k - 1)) := by
  sorry

end OMA.S_arxiv_2306_07911
