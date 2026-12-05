import Mathlib

/-!
# Additivity and nonnegativity of excess in weight 13

Samir Canning, Hannah Larson, Sam Payne, and Thomas Willwacher,
*The motivic structures LS₁₂ and S₁₆ in the cohomology of moduli spaces of curves*,
Lemma 3.1 and equations (3.1)–(3.2).
https://arxiv.org/abs/2411.12652

The numerical data of a blown-up component consist of its loop order and
the counts of epsilon, omega, and numbered legs. A tree has at least two
legs and the edge with two omega legs vanishes by odd symmetry. Each
component has nonnegative excess, and their sum is the excess of the graph.
-/

namespace OMA.S_arxiv_2411_12652

open scoped BigOperators

structure Component where
  loops : ℕ
  epsilon : ℕ
  omega : ℕ
  numbered : ℕ
  attached : 0 < epsilon + omega
  treeLegs : loops = 0 → 2 ≤ epsilon + omega + numbered
  noOmegaEdge : loops = 0 → epsilon = 0 → numbered = 0 → omega ≠ 2

def Component.genus (C : Component) : ℤ :=
  (C.loops : ℤ) + C.epsilon + C.omega - 1

def Component.excess (C : Component) : ℤ :=
  3 * C.genus + 2 * C.numbered - 2 * C.omega

theorem main : ∀ {ι : Type*} (s : Finset ι) (C : ι → Component) (g n : ℕ),
    (g : ℤ) = 1 + (∑ i ∈ s, (C i).genus) →
    (n : ℤ) = (∑ i ∈ s, ((C i).numbered : ℤ)) →
    (∑ i ∈ s, ((C i).omega : ℤ)) = 11 →
    3 * (g : ℤ) + 2 * n - 25 = (∑ i ∈ s, (C i).excess) ∧
      ∀ i ∈ s, 0 ≤ (C i).excess := by
  sorry

end OMA.S_arxiv_2411_12652
