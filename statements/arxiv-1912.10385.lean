import Mathlib

/-!
# Box count in a Y-shaped quiver ladder

Elana Kalashnikov, *Laurent polynomial mirrors for quiver flag zero loci*,
Lemma 4.3, using its expression for the dimension by Grassmannian stages.
https://arxiv.org/abs/1912.10385

At each nonsource vertex, the unique nonsource predecessor contributes
its rank to the Grassmannian input dimension. The ladder uses the cumulative
number of source arrows minus the rank as its horizontal coordinate.
Boxes are indexed by their strip and local coordinates, which are unchanged
by reflecting the second leg. The strip at the common vertex is counted once.
-/

namespace OMA.S_arxiv_1912_10385

def previous {ι : Type*} (parent : ι → Option ι) (data : ι → ℕ) (i : ι) : ℕ :=
  ((parent i).map data).getD 0

def width {ι : Type*} (sourcePaths rank : ι → ℕ) (i : ι) : ℕ :=
  sourcePaths i - rank i

abbrev Boxes {ι : Type*} (parent : ι → Option ι) (sourcePaths rank : ι → ℕ) :=
  Σ i : ι, Fin (width sourcePaths rank i - previous parent (width sourcePaths rank) i) ×
    Fin (rank i)

theorem main : ∀ {ι : Type*} [Fintype ι] (parent : ι → Option ι)
    (sourceArrows sourcePaths rank : ι → ℕ),
    (∀ i, sourcePaths i = sourceArrows i + previous parent sourcePaths i) →
    (∀ i, rank i ≤ sourcePaths i) →
    (∀ i, rank i ≤ sourceArrows i + previous parent rank i) →
    Fintype.card (Boxes parent sourcePaths rank) =
      ∑ i, rank i * (sourceArrows i + previous parent rank i - rank i) := by
  sorry

end OMA.S_arxiv_1912_10385
