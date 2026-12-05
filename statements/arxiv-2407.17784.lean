import Mathlib

namespace OMA.S_arxiv_2407_17784

/-- The restriction `w|_{u,v}` of a word `w` to the two letters `u` and `v`. -/
def restrict {V : Type} [DecidableEq V] (w : List V) (u v : V) : List V :=
  w.filter (fun x => x = u ∨ x = v)

/-- The number of defects of a word: positions where two consecutive letters are equal,
that is, occurrences of a factor `xx`. In a restriction `w|_{u,v}` these are exactly the
occurrences of the factors `uu` and `vv`. -/
def defects {V : Type} [DecidableEq V] (w : List V) : ℕ :=
  (w.zip w.tail).countP (fun p => p.1 = p.2)

/-- A graph `G` is `k`-11-representable (Remmel; Cheon, Kim, Kim, Kitaev, Mojallal, Sun,
2019) if there is a word `w` over the vertex set, in which every vertex occurs, such that
for all distinct vertices `u` and `v`, `u` and `v` are adjacent if and only if the
restriction `w|_{u,v}` contains at most `k` occurrences of the factors `uu` or `vv`.
The `0`-11-representable graphs are exactly the word-representable graphs. -/
def IsK11Representable {V : Type} [DecidableEq V] (k : ℕ) (G : SimpleGraph V) : Prop :=
  ∃ w : List V, (∀ v, v ∈ w) ∧
    ∀ u v, u ≠ v → (G.Adj u v ↔ defects (restrict w u v) ≤ k)

/-- Futorny, Kitaev and Pyatkin, New tools to study 1-11-representation of graphs
(arXiv:2407.17784): Cheon et al. showed that every graph is 2-11-representable, while it
is unknown whether every graph is 1-11-representable.

The answer is yes: every finite graph is 1-11-representable (Hefty, Horn and Muir,
k-11-representations of graphs, revisited, Proc. Edinburgh Math. Soc. 69 (2026),
Theorem 2.2). -/
theorem main : ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V),
    IsK11Representable 1 G := by
  sorry

end OMA.S_arxiv_2407_17784
