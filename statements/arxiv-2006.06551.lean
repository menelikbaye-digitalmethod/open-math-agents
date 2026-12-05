import Mathlib

/-!
# Upper bounding rainbow connection number by forest number

Source: https://arxiv.org/abs/2006.06551 (L. Sunil Chandran, Davis Issac, Juho Lauri,
Erik Jan van Leeuwen), abstract and Section 1.

Abstract of the source (excerpt): A path in an edge-colored graph is rainbow if no two edges of
it are colored the same, and the graph is rainbow-connected if there is a rainbow path between
each pair of its vertices. The minimum number of colors needed to rainbow-connect a graph `G` is
the rainbow connection number of `G`, denoted by `rc(G)`. [...] We ask whether there is a
stronger connection between tree-like structures and rainbow coloring than that is implied by
the above trivial argument. For instance, is it possible to find an upper bound of `t(G) - 1`
for `rc(G)`, where `t(G)` is the number of vertices in the largest induced tree of `G`? The
answer turns out to be negative, as there are counter-examples that show that even `c * t(G)`
is not an upper bound for `rc(G)` for any given constant `c`. [...]

Result of the source formalized here: the negative answer to the question in the abstract. For
every constant `c` there is a finite connected graph `G` with `rc(G) > c * t(G)`; in particular
`rc(G) ≤ t(G) - 1` fails in general. (Section 1 of the source: `K_k` with a pendant vertex
attached to each vertex has `rc = k` and `t = 4`.)

Formalization notes:
* An edge colouring with `k` colours is a map `Sym2 V → Fin k`; only its values on edges of `G`
  matter. It rainbow-connects `G` when every two vertices are joined by a path of `G` whose
  edges have pairwise distinct colours.
* `rc G` is the least `k` admitting a rainbow-connecting colouring with `k` colours.
* `t G` is the largest cardinality of a finite vertex set `S` whose induced subgraph is a tree.
* The positive result of the source, `rc(G) ≤ f(G) + 2` for the forest number `f(G)`
  (Theorem 1), is not asserted here.
-/

namespace OMA.S_arxiv_2006_06551

open SimpleGraph

/-- The colouring `col` with `k` colours rainbow-connects `G`: any two vertices are joined by a
path whose edges receive pairwise distinct colours. -/
def RainbowConnects {V : Type} (G : SimpleGraph V) (k : ℕ) (col : Sym2 V → Fin k) : Prop :=
  ∀ u v : V, ∃ p : G.Walk u v, p.IsPath ∧ (p.edges.map col).Nodup

/-- The rainbow connection number `rc(G)`: the least number of colours of a rainbow-connecting
edge colouring of `G`. -/
noncomputable def rc {V : Type} (G : SimpleGraph V) : ℕ :=
  sInf {k : ℕ | ∃ col : Sym2 V → Fin k, RainbowConnects G k col}

/-- `t(G)`: the number of vertices of a largest induced tree of `G`. -/
noncomputable def t {V : Type} (G : SimpleGraph V) : ℕ :=
  sSup {n : ℕ | ∃ S : Finset V, S.card = n ∧ (G.induce (S : Set V)).IsTree}

/-- For every constant `c` there is a finite connected graph whose rainbow connection number
exceeds `c` times the number of vertices of its largest induced tree. -/
theorem main :
    ∀ c : ℕ, ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V),
      G.Connected ∧ c * t G < rc G := by
  sorry

end OMA.S_arxiv_2006_06551
