import Mathlib

/-!
# the minimum possible value of the order of a graph G which is a finite union of N-order complete graphs

Source: https://mathoverflow.net/questions/142960
Credit: @faddat

The question: Let `N` be a positive integer, `G` be a simple graph and `H_1, H_2, ..., H_k` be a
family of subgraphs of `G` which satisfy:

1. every `H_i` is a `N`-order complete graph;
2. the union of `H_i` is `G`;
3. the maximal clique size of `G` is `N`;
4. `H_i` is not equal to `H_j` and the intersection of `H_i` and `H_j` is not empty for any
   different `i` and `j`;
5. the intersection of `H_i` is empty.

I want to ask what is the minimum possible value of the order of `G`.

The answer on the source page (using a lemma of Hajnal) is `2N`. This is what is stated here:
for every `N ≥ 3`, the least number `n` of vertices of a graph `G` admitting such a family is
`2 * N`.

Interpretation choices.

* The graph `G` has vertex set `Fin n`, so its order is `n`.
* A complete subgraph of order `N` is determined by its vertex set, so the family
  `H_1, ..., H_k` of pairwise different subgraphs is given as a finite set `F` of finite vertex
  sets, each an `N`-clique of `G` (`G.IsNClique N H`). The family is nonempty (`k ≥ 1`); the
  number `k` is not fixed by the question and is not fixed here.
* Condition 2 (union of graphs = union of vertex sets and union of edge sets) says that every
  vertex of `G` lies in some `H_i` and every edge of `G` lies in some `H_i`.
* Condition 3: `G` has no clique with `N + 1` vertices (it has cliques with `N` vertices by 1).
* Condition 5 is read, as in the comments on the source page, as: no vertex lies in all `H_i`.
* The hypothesis `3 ≤ N` is needed: for `N = 1` and `N = 2` no such graph exists at all
  (three pairwise meeting edges without a common vertex form a triangle), so there is no
  minimum; the source answer's range `3 ≤ k ≤ 2 ^ (N - 1)` is nonempty exactly when `N ≥ 3`.
-/

namespace OMA.S_mo_142960

/-- `Config N n G F`: the graph `G` on `n` vertices together with the family `F` of vertex sets
of the subgraphs `H_i` satisfies conditions 1 to 5 of the question. -/
def Config (N n : ℕ) (G : SimpleGraph (Fin n)) (F : Finset (Finset (Fin n))) : Prop :=
  F.Nonempty ∧
  (∀ H ∈ F, G.IsNClique N H) ∧
  ((∀ v : Fin n, ∃ H ∈ F, v ∈ H) ∧ (∀ u v : Fin n, G.Adj u v → ∃ H ∈ F, u ∈ H ∧ v ∈ H)) ∧
  G.CliqueFree (N + 1) ∧
  (∀ H ∈ F, ∀ H' ∈ F, H ≠ H' → (H ∩ H').Nonempty) ∧
  (¬ ∃ v : Fin n, ∀ H ∈ F, v ∈ H)

/-- For `N ≥ 3`, the minimum possible order of `G` is `2 * N`. -/
theorem main :
    ∀ N : ℕ, 3 ≤ N →
      IsLeast {n : ℕ | ∃ (G : SimpleGraph (Fin n)) (F : Finset (Finset (Fin n))),
        Config N n G F} (2 * N) := by
  sorry

end OMA.S_mo_142960
