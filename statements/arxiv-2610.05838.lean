import Mathlib

/-!
# Pairwise touching axis-parallel segments share a unique point (triangles and K_4 in B_0-CPG)

Source: https://arxiv.org/abs/2610.05838 (Bin Sun, Shou-Jun Xu, Yu Yang, Resolving Two Open Problems
of Planar B_k-CPG Recognition: k = 0, 1, Lemma 3.1)

> In a $B_0$-CPG representation, the segments of a triangle have a unique common point. The segments
> of a $K_4$ also have a unique common point, and this point is an endpoint of all four segments.
> In particular, the diamond $K_4-e$ is not $B_0$-CPG.

What is stated: the first two sentences of Lemma 3.1 (a lemma of the paper, not its main NP-completeness
theorems; the last sentence about the diamond is not stated here). In a B_0-CPG representation the
vertices are non-degenerate axis-parallel segments that are pairwise interiorly disjoint, and adjacent
vertices have segments sharing a point. So: (1) three such segments that pairwise intersect have exactly
one common point; (2) four such segments that pairwise intersect have exactly one common point, and it
is an endpoint of each of the four. The statement is over the real plane, which contains the grid
representations of the paper as a special case.

Conventions: the segment of vertex `i` has endpoints `a i` and `b i` in `ℝ × ℝ`; it is the Mathlib
`segment ℝ (a i) (b i)` (closed) and its interior is `openSegment ℝ (a i) (b i)` (the segment without
its two endpoints, as `a i ≠ b i`). Axis-parallel means the endpoints share a coordinate. Interiorly
disjoint means the open segments are disjoint; adjacency (touching) is used only through the fact that
the two closed segments share a point.
-/

namespace OMA.S_arxiv_2610_05838

theorem main :
    (∀ a b : Fin 3 → ℝ × ℝ,
      (∀ i, a i ≠ b i) →
      (∀ i, (a i).1 = (b i).1 ∨ (a i).2 = (b i).2) →
      (∀ i j, i ≠ j → (segment ℝ (a i) (b i) ∩ segment ℝ (a j) (b j)).Nonempty) →
      (∀ i j, i ≠ j → Disjoint (openSegment ℝ (a i) (b i)) (openSegment ℝ (a j) (b j))) →
      ∃! p : ℝ × ℝ, ∀ i, p ∈ segment ℝ (a i) (b i)) ∧
    (∀ a b : Fin 4 → ℝ × ℝ,
      (∀ i, a i ≠ b i) →
      (∀ i, (a i).1 = (b i).1 ∨ (a i).2 = (b i).2) →
      (∀ i j, i ≠ j → (segment ℝ (a i) (b i) ∩ segment ℝ (a j) (b j)).Nonempty) →
      (∀ i j, i ≠ j → Disjoint (openSegment ℝ (a i) (b i)) (openSegment ℝ (a j) (b j))) →
      ∃ p : ℝ × ℝ, (∀ i, p ∈ segment ℝ (a i) (b i) ∧ (p = a i ∨ p = b i)) ∧
        ∀ q : ℝ × ℝ, (∀ i, q ∈ segment ℝ (a i) (b i)) → q = p) := by
  sorry

end OMA.S_arxiv_2610_05838
