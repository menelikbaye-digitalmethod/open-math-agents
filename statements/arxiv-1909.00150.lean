import Mathlib

/-!
# The inclusion chromatic index of a graph

Source: J. Kwaśny, J. Przybyło, *On inclusion chromatic index of a graph*,
https://arxiv.org/abs/1909.00150 (the conjecture of the abstract, v1)
Credit: @SulkBash

## The problem (as the source states it)

Let $\chi'_\subset(G)$ be the least number of colours necessary to properly colour the edges of a
graph $G$ with minimum degree $\delta \ge 2$ so that the set of colours incident with any vertex is
not contained in a set of colours incident to any of its neighbours.

**Conjecture.** $\chi'_\subset(G) \le \lceil (1 + \frac{1}{\delta - 1}) \Delta \rceil$ for every
connected graph $G$ with $\delta \ge 2$ which is not isomorphic to $C_5$, where $\delta$ and
$\Delta$ are the minimum and maximum degree of $G$.

## Formalization notes

* **Graphs.** `G` is a finite simple graph on a vertex type `V`. `δ = G.minDegree` and
  `Δ = G.maxDegree`.
* **Edge colourings.** A colouring with `k` colours is a map `c : Sym2 V → Fin k`; only its values
  on edges of `G` matter. It is *proper* when two distinct edges `uv`, `uw` at a common vertex `u`
  get distinct colours.
* **Incident colours.** `incidentColours G c v` is the set of colours `c(vw)` over the neighbours
  `w` of `v`. The colouring is *inclusion-free* when `incidentColours G c u` is not a subset of
  `incidentColours G c v` for every pair of adjacent vertices `u`, `v` (in both orders, since
  adjacency is symmetric).
* **The bound.** `χ'_⊂(G) ≤ B` means that an inclusion-free proper edge colouring with at most `B`
  colours exists, which we state as one with colours in `Fin B` (unused colours are allowed). The
  bound `⌈(1 + 1/(δ - 1)) Δ⌉` is computed in `ℚ`; it makes sense since `δ - 1 ≥ 1`.
* **The exception.** `G` is not isomorphic to `C_5 = SimpleGraph.cycleGraph 5`.
-/

namespace OMA.S_arxiv_1909_00150

/-- The set of colours `c(vw)` on the edges `vw` of `G` at the vertex `v`. -/
def incidentColours {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ}
    (c : Sym2 V → Fin k) (v : V) : Finset (Fin k) :=
  (G.neighborFinset v).image fun w => c s(v, w)

/-- `c` is a proper edge colouring of `G` in which the colour set at no vertex is contained in the
colour set at one of its neighbours. -/
def IsInclusionFreeColouring {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {k : ℕ} (c : Sym2 V → Fin k) : Prop :=
  (∀ u v w : V, G.Adj u v → G.Adj u w → v ≠ w → c s(u, v) ≠ c s(u, w)) ∧
  (∀ u v : V, G.Adj u v → ¬ incidentColours G c u ⊆ incidentColours G c v)

/-- The Kwaśny–Przybyło conjecture: every connected finite graph with minimum degree `δ ≥ 2`,
other than `C_5`, has an inclusion-free proper edge colouring with `⌈(1 + 1/(δ - 1)) Δ⌉`
colours. -/
theorem main :
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      G.Connected → 2 ≤ G.minDegree → IsEmpty (G ≃g SimpleGraph.cycleGraph 5) →
        ∃ c : Sym2 V → Fin ⌈((1 : ℚ) + 1 / ((G.minDegree : ℚ) - 1)) * (G.maxDegree : ℚ)⌉₊,
          IsInclusionFreeColouring G c := by
  sorry

end OMA.S_arxiv_1909_00150
