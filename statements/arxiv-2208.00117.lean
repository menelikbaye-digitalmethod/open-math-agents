import Mathlib

/-!
# The independence number is the largest order of an augmented independent set

Source: https://arxiv.org/abs/2208.00117, Lemma 4 (Tom Bohman and Jakob Hofstad, "Two-Point
Concentration of the Independence Number of the Random Graph")

In a graph G, a vertex set S is an augmented independent set of order k if for some r ≥ 0 it has
k + r vertices, the graph induced on S is a matching with exactly r edges, and every vertex outside
S has at least two neighbours in S. Lemma 4 of the paper: for any graph G, the independence number
of G equals k if and only if G has an augmented independent set of order k but none of any larger
order.

Modelling notes. The graph is finite (the paper applies the lemma to the random graph on n
vertices), on an arbitrary finite vertex type. The condition that the induced graph on S is a
matching is stated as: every vertex of S has at most one neighbour in S. The number of edges
induced on S is the cardinality of the set of edges of G with both endpoints in S. The independence
number is Mathlib's `SimpleGraph.indepNum`. This is the paper's deterministic Lemma 4 only; the
two-point concentration theorem and the open question on the intermediate range of p mentioned in
the abstract are not what is stated here.
-/

namespace OMA.S_arxiv_2208_00117

/-- `S` is an augmented independent set of order `k` in `G`: for some `r`, `S` has `k + r`
vertices, `G` has exactly `r` edges inside `S`, these edges are pairwise disjoint (every vertex of
`S` has at most one neighbour in `S`), and every vertex outside `S` has at least two neighbours
in `S`. -/
def IsAugmentedIndepSet {V : Type*} (G : SimpleGraph V) (k : ℕ) (S : Finset V) : Prop :=
  ∃ r : ℕ, S.card = k + r ∧
    {e : Sym2 V | e ∈ G.edgeSet ∧ ∀ x ∈ e, x ∈ S}.ncard = r ∧
    (∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, G.Adj a b → G.Adj a c → b = c) ∧
    ∀ v, v ∉ S → 2 ≤ {u : V | u ∈ S ∧ G.Adj v u}.ncard

theorem main : ∀ {V : Type*} [Fintype V] (G : SimpleGraph V) (k : ℕ),
    G.indepNum = k ↔
      (∃ S : Finset V, IsAugmentedIndepSet G k S) ∧
        ∀ k' : ℕ, k < k' → ¬ ∃ S : Finset V, IsAugmentedIndepSet G k' S := by
  sorry

end OMA.S_arxiv_2208_00117
