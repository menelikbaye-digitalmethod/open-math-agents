import Mathlib

/-!
# Regular triangle-saturated graphs of prescribed orders

Source: https://arxiv.org/abs/2103.08831, Theorem 3.2 of
*Regular saturated graphs and sum-free sets*, by Craig Timmons.

For n = 3k + r with r in {0, 1, 2}, if n ≥ 20 or
n is one of 5, 8, 10, 11, 13, 14, 16, 17, there is a triangle-saturated
graph of order n and degree k + r - 1. A triangle-free graph is
triangle-saturated when each pair of distinct nonadjacent vertices has
a common neighbor.
-/

namespace OMA.S_arxiv_2103_08831

def RegularSaturated (n d : ℕ) [NeZero n] : Prop :=
  ∃ G : SimpleGraph (ZMod n), ∃ dec : DecidableRel G.Adj,
    (∀ x, (@Finset.filter _ (G.Adj x) (dec x) Finset.univ).card = d) ∧
    (∀ x y z, G.Adj x y → G.Adj y z → ¬ G.Adj x z) ∧
    (∀ x y, x ≠ y → ¬ G.Adj x y → ∃ z, G.Adj x z ∧ G.Adj y z)

theorem main : ∀ n : ℕ, ∀ [NeZero n],
    (20 ≤ n ∨ n ∈ ({5, 8, 10, 11, 13, 14, 16, 17} : Finset ℕ)) →
    RegularSaturated n (n / 3 + n % 3 - 1) := by
  sorry

end OMA.S_arxiv_2103_08831
