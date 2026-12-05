import Mathlib

/-!
# Maximal number of edges in a DAG with bounded out-degree

Source: https://mathoverflow.net/questions/77804
Credit: @marcusbuffett

Question (MathOverflow 77804, 2011). How does one build a directed acyclic graph on `N` nodes
such that (1) the degree of every node is bounded by `k`, and (2) the number of edges is maximal?
Without condition (1) the maximum is `N (N - 1) / 2`.

The asker's own answer makes the degree condition precise as a bound on the number of edges
leaving each node: start with a maximal DAG on `k` nodes and repeatedly add a node with `k`
edges towards the graph built so far. It states that for `N > k` the maximum is
`k (N - k) + k (k - 1) / 2`.

`main` states this: for `k ≤ N`, the largest number of edges of a directed acyclic graph on `N`
vertices in which every vertex has out-degree at most `k` is `k (N - k) + k (k - 1) / 2`.

Conventions:
* Vertices are `Fin N`; a directed graph is its set of edges `E ⊆ Fin N × Fin N`, an edge
  `(a, b)` going from `a` to `b`.
* Acyclic: no vertex reaches itself along a nonempty directed path (this also excludes loops).
* The out-degree of `v` is the number of edges `(v, b) ∈ E`.
-/

namespace OMA.S_mo_77804

/-- No vertex reaches itself by a nonempty directed path. -/
def IsAcyclic (N : ℕ) (E : Finset (Fin N × Fin N)) : Prop :=
  ∀ v : Fin N, ¬ Relation.TransGen (fun a b => (a, b) ∈ E) v v

/-- Every vertex has at most `k` outgoing edges. -/
def OutDegLe (N k : ℕ) (E : Finset (Fin N × Fin N)) : Prop :=
  ∀ v : Fin N, (E.filter (fun e => e.1 = v)).card ≤ k

/-- For `k ≤ N`, the maximal number of edges of a DAG on `N` vertices with out-degrees at most
`k` is `k (N - k) + k (k - 1) / 2`. -/
theorem main : ∀ N k : ℕ, k ≤ N →
    IsGreatest {m : ℕ | ∃ E : Finset (Fin N × Fin N), IsAcyclic N E ∧ OutDegLe N k E ∧ E.card = m}
      (k * (N - k) + k * (k - 1) / 2) := by
  sorry

end OMA.S_mo_77804
