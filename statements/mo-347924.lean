import Mathlib

/-!
# Representing graphs as induced subgraphs of Hom(H,K)

Source: https://mathoverflow.net/questions/347924 (Dominic van der Zypen, 9 December 2019).

For simple undirected graphs `H` and `K`, the question turns the set `Hom(H,K)` of graph
homomorphisms `H → K` into a simple undirected graph: two homomorphisms `f` and `g` are adjacent
when `{f(v), g(v)}` is an edge of `K` for every vertex `v` of `H`. It then asks whether every
simple undirected graph `G` is isomorphic to an induced subgraph of `Hom(H,K)` for some simple
undirected graphs `H` and `K` with `|V(H)| > 1`. A positive answer is sketched in the comments
under the question.

Formalization choices:

* `homGraph H K` is the graph on `H →g K` described above. Its adjacency also asks `f ≠ g`.
  The source notes that the edge condition already forces `f ≠ g` when `V(H)` is nonempty; the
  extra conjunct only matters when `V(H)` is empty (then the condition holds vacuously and would
  put a loop at the unique homomorphism), and it is needed for a `SimpleGraph`, which has no
  loops. Under the hypothesis `|V(H)| > 1` of the question it changes nothing.
* `|V(H)| > 1` is `Nontrivial W`, where `W` is the vertex type of `H`: there are two different
  vertices. This is the reading of `|V(H)| > 1` for every cardinality, finite or infinite.
* `G` is isomorphic to an induced subgraph of `homGraph H K` exactly when there is a graph
  embedding `G ↪g homGraph H K`: an injective map that preserves and reflects adjacency, so it is
  an isomorphism from `G` onto the subgraph of `homGraph H K` induced on its image.
* The graphs `G`, `H`, `K` may be infinite; their vertex types live in one arbitrary universe.
-/

namespace OMA.S_mo_347924

universe u

/-- The graph on the homomorphisms `H →g K`: `f` and `g` are adjacent when `f ≠ g` and
`f v` is adjacent to `g v` in `K` for every vertex `v` of `H`. The conjunct `f ≠ g` only matters
when `H` has no vertices; it keeps the graph loopless. -/
def homGraph {W U : Type u} (H : SimpleGraph W) (K : SimpleGraph U) : SimpleGraph (H →g K) where
  Adj f g := f ≠ g ∧ ∀ v, K.Adj (f v) (g v)
  symm := ⟨fun _ _ h => ⟨h.1.symm, fun v => (h.2 v).symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- Every simple undirected graph `G` is isomorphic to an induced subgraph of `homGraph H K`
for some simple undirected graphs `H`, `K` where `H` has more than one vertex. -/
theorem main :
    ∀ (V : Type u) (G : SimpleGraph V), ∃ (W U : Type u) (H : SimpleGraph W)
      (K : SimpleGraph U), Nontrivial W ∧ Nonempty (G ↪g homGraph H K) := by
  sorry

end OMA.S_mo_347924
