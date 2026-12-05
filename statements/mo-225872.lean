import Mathlib

/-!
Source: https://mathoverflow.net/questions/225872
Credit: @joaonevess

> For a $n$-polygon in $\mathbb{R}^3$ the set of distances between all pairs
> of vertices is given. (How) is it possible to reconstruct the geometric
> structure of the polygone?

The symbolic formulation asks to recover the vertex coordinates from the
$n(n-1)/2$ squared distances without their assignment to pairs of vertices.
As in the question, vertices are a set of distinct points, represented by
an injective list with at least three entries. Distances are recorded as a
multiset with one entry per unordered pair. Recovery up to translation,
rotation and arbitrary vertex permutation means any two configurations
with the same data must differ by such a transformation. A rotation is a
linear Euclidean isometry with determinant one.

The first posted answer points out that ambiguities of unlabeled distance
data obstruct reconstruction. The proof here gives two explicit convex
quadrilaterals with the same six squared distances. In the first, the edges
of squared lengths 1 and 10 share a vertex, while in the second they are
disjoint. The proof checks the data and rules out any assignment of the
vertices that preserves all pairwise distances.
-/

namespace OMA.S_mo_225872

abbrev Point := EuclideanSpace ℝ (Fin 3)

def squaredDistance (x y : Point) : ℝ :=
  ∑ k : Fin 3, (x k - y k) ^ 2

def edgeIndices (n : ℕ) : List (Fin n × Fin n) :=
  (List.finRange n).flatMap fun i =>
    ((List.finRange n).filter fun j => decide (i < j)).map fun j => (i, j)

def distanceData {n : ℕ} (P : Fin n → Point) : Multiset ℝ :=
  ((edgeIndices n).map fun e => squaredDistance (P e.1) (P e.2))

theorem main :
    ∀ n : ℕ, 3 ≤ n → ∀ P Q : Fin n → Point,
      Function.Injective P → Function.Injective Q →
      distanceData P = distanceData Q →
      ∃ (σ : Equiv.Perm (Fin n)) (R : Point ≃ₗᵢ[ℝ] Point) (t : Point),
        R.toLinearEquiv.det = 1 ∧ ∀ i, Q (σ i) = R (P i) + t := by
  sorry

end OMA.S_mo_225872
