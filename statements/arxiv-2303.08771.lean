import Mathlib

/-!
# Strong arboricity of graphs

Source: https://arxiv.org/abs/2303.08771 (Tomasz Bartnicki, Sebastian Czerwiński,
Jarosław Grytczuk, Zofia Miechowicz), abstract, Section 1 and Theorem 1.

Abstract of the source (excerpt): An edge coloring of a graph `G` is woody if no cycle is
monochromatic. [...] A coloring of `G` is strongly woody if after contraction of any single edge
it is still woody. In other words, not only any cycle in `G` can be monochromatic but also any
broken cycle, i.e., a simple path arising by deleting a single edge from the cycle. The least
number of colors in a strongly woody coloring of `G` is denoted by `ζ(G)` and called the strong
arboricity of `G`. We prove that `ζ(G) ≤ χ_a(G)`, where `χ_a(G)` is the acyclic chromatic number
of `G` (the least number of colors in a proper vertex coloring without a 2-colored cycle). [...]

Definitions of the source:
* a broken cycle of `G` is a subgraph `C - e` for a cycle `C` of `G` and an edge `e` of `C`.
  Removing an edge `e = uv` from a cycle leaves a path from `u` to `v` with at least two edges,
  and conversely a path from `u` to `v` with at least two edges together with an edge `uv` of
  `G` is a cycle. So the broken cycles are exactly the paths with at least two edges whose two
  end vertices are adjacent in `G`;
* an edge coloring is strongly woody if no broken cycle is monochromatic;
* a vertex coloring is acyclic if it is proper and no cycle of `G` is 2-colored, that is, the
  vertices of every cycle receive at least three different colors.

Formalization notes:
* `main` is Theorem 1 of the source, the first result of its abstract: every finite simple
  graph satisfies `ζ(G) ≤ χ_a(G)`, with `ζ(G)` and `χ_a(G)` the least numbers of colors (taken
  from `Fin k`) of a strongly woody edge coloring and of an acyclic vertex coloring.
* Edges of `G` are elements of `Sym2 V`; an edge coloring is a map `Sym2 V → Fin k` (its values
  off the edge set of `G` play no role). Cycles and paths are `SimpleGraph.Walk.IsCycle` and
  `SimpleGraph.Walk.IsPath`.
* The bounds `ζ(G) ≤ 5` for planar graphs and `ζ(G) ≤ 4 arb(G)^2` of the abstract, and its
  conjecture `ζ(G) ≤ 4` for planar graphs, are not asserted here.
-/

namespace OMA.S_arxiv_2303_08771

variable {V : Type}

/-- An acyclic vertex coloring with `k` colors: a proper coloring in which no cycle is
2-colored, i.e. there are no two colors `a, b` such that every vertex of the cycle gets `a`
or `b`. -/
def IsAcyclicColoring (G : SimpleGraph V) {k : ℕ} (f : V → Fin k) : Prop :=
  (∀ u v : V, G.Adj u v → f u ≠ f v) ∧
    ∀ (u : V) (p : G.Walk u u), p.IsCycle →
      ¬ ∃ a b : Fin k, ∀ x ∈ p.support, f x = a ∨ f x = b

/-- A strongly woody edge coloring with `k` colors: no broken cycle is monochromatic, where a
broken cycle is a path from `u` to `v` with at least two edges such that `u` and `v` are
adjacent. -/
def IsStronglyWoody (G : SimpleGraph V) {k : ℕ} (c : Sym2 V → Fin k) : Prop :=
  ∀ (u v : V) (p : G.Walk u v), p.IsPath → 2 ≤ p.length → G.Adj u v →
    ¬ ∃ a : Fin k, ∀ e ∈ p.edges, c e = a

/-- The acyclic chromatic number `χ_a(G)`: the least number of colors of an acyclic vertex
coloring. -/
noncomputable def acyclicChromaticNumber (G : SimpleGraph V) : ℕ :=
  sInf {k : ℕ | ∃ f : V → Fin k, IsAcyclicColoring G f}

/-- The strong arboricity `ζ(G)`: the least number of colors of a strongly woody edge
coloring. -/
noncomputable def strongArboricity (G : SimpleGraph V) : ℕ :=
  sInf {k : ℕ | ∃ c : Sym2 V → Fin k, IsStronglyWoody G c}

theorem main : ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    strongArboricity G ≤ acyclicChromaticNumber G := by
  sorry

end OMA.S_arxiv_2303_08771
