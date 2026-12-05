import Mathlib

/-!
# Complete bipartite graphs admit modulo-3-orientations

Source: https://arxiv.org/abs/2008.09692, Lemma 24 (Christoph Hertrich, Felix Schröder and
Raphael Steiner, "Coloring Drawings of Graphs")

An orientation of a graph is a modulo-3-orientation (Definition 17 of the paper) if at every
vertex the excess, that is the out-degree minus the in-degree, is divisible by 3. Lemma 24 of the
paper states that for all natural numbers m, n ≥ 2 the complete bipartite graph K_{m,n} admits a
modulo-3-orientation. The paper records this as a folklore fact and uses it in the proof of its
Proposition 25.

Modelling notes: the two sides of K_{m,n} are `Fin m` and `Fin n`, and every pair (i, j) is an
edge. An orientation is a function `f : Fin m → Fin n → Bool`, where `f i j = true` means that the
edge between left vertex i and right vertex j is directed from i to j, and `f i j = false` means
that it is directed from j to i. The out-degree and in-degree of each vertex are then the
cardinalities below. This is Lemma 24 only; the conjectures and open questions of the paper are
not what is stated here.
-/

namespace OMA.S_arxiv_2008_09692

/-- The excess (out-degree minus in-degree) of the left vertex `i` of K_{m,n} in the orientation
`f`, where `f i j = true` means the edge ij is directed from the left vertex i to the right
vertex j. -/
def excessLeft {m n : ℕ} (f : Fin m → Fin n → Bool) (i : Fin m) : ℤ :=
  ((Finset.univ.filter fun j => f i j = true).card : ℤ) -
    ((Finset.univ.filter fun j => f i j = false).card : ℤ)

/-- The excess (out-degree minus in-degree) of the right vertex `j` of K_{m,n} in the orientation
`f`: the edges directed away from j are those with `f i j = false`. -/
def excessRight {m n : ℕ} (f : Fin m → Fin n → Bool) (j : Fin n) : ℤ :=
  ((Finset.univ.filter fun i => f i j = false).card : ℤ) -
    ((Finset.univ.filter fun i => f i j = true).card : ℤ)

/-- The orientation `f` of K_{m,n} is a modulo-3-orientation: the excess at every vertex is
divisible by 3. -/
def IsModThreeOrientation {m n : ℕ} (f : Fin m → Fin n → Bool) : Prop :=
  (∀ i, (3 : ℤ) ∣ excessLeft f i) ∧ (∀ j, (3 : ℤ) ∣ excessRight f j)

theorem main : ∀ m n : ℕ, 2 ≤ m → 2 ≤ n →
    ∃ f : Fin m → Fin n → Bool, IsModThreeOrientation f := by
  sorry

end OMA.S_arxiv_2008_09692
