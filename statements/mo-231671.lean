import Mathlib

/-!
# Does a unique k-optimal tour have globally minimum length?

Source: https://mathoverflow.net/questions/231671

This is the final question in Generating uniquely k-optimal point sets. A k-optimal tour is
a tour that cannot be shortened by exchanging k or fewer edges. Does uniqueness of the
k-optimal tour imply that it is an optimal tour through the point set?

Formalization notes
* An embedding of `Fin n` into the Euclidean plane enumerates a finite set of distinct points.
* A tour is the multiset of undirected edges from a cyclic ordering of all n points. Using
  edge multisets identifies rotations and reversals, and counts both traversals of the edge
  in a two-point tour. The empty tour has length zero and the one-point tour has a zero-length
  loop.
* The multiset difference counts the edges removed from a tour to get another tour. Both tours
  have n edges, so the same number of edges is inserted. The Euclidean distances of all
  traversed edges are summed to get the tour length.
* A disproof would exhibit a finite point set with a unique k-optimal tour whose length
  exceeds that of another tour.
-/

namespace OMA.S_mo_231671

abbrev Point := EuclideanSpace ℝ (Fin 2)

def next {n : ℕ} (i : Fin n) : Fin n :=
  ⟨(i.val + 1) % n, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩

def tourEdges {n : ℕ} (order : Equiv.Perm (Fin n)) : Multiset (Sym2 (Fin n)) :=
  (Finset.univ : Finset (Fin n)).val.map fun i => s(order i, order (next i))

noncomputable def tours (n : ℕ) : Finset (Multiset (Sym2 (Fin n))) := by
  classical
  exact Finset.univ.image (tourEdges (n := n))

noncomputable def tourLength {n : ℕ} (points : Fin n ↪ Point)
    (tour : Multiset (Sym2 (Fin n))) : ℝ :=
  (tour.map (Sym2.lift ⟨fun i j => dist (points i) (points j),
    fun i j => dist_comm (points i) (points j)⟩)).sum

def locallyOptimal {n : ℕ} (points : Fin n ↪ Point) (k : ℕ)
    (tour : Multiset (Sym2 (Fin n))) : Prop := by
  classical
  exact tour ∈ tours n ∧ ∀ other ∈ tours n, (tour - other).card ≤ k →
    tourLength points tour ≤ tourLength points other

theorem main : ∀ (n : ℕ) (points : Fin n ↪ Point) (k : ℕ),
    (∃! tour, locallyOptimal points k tour) →
    ∀ tour, locallyOptimal points k tour →
      ∀ other ∈ tours n, tourLength points tour ≤ tourLength points other := by
  sorry

end OMA.S_mo_231671
