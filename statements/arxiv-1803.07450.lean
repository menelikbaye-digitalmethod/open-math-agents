import Mathlib

/-!
# Equitable choosability of total graphs

Source: https://arxiv.org/abs/1803.07450
(Total Equitable List Coloring)
Credit: @faddat

From the abstract: in the spirit of Fu's conjecture, we conjecture that for any simple
graph G, T(G) is equitably k-choosable whenever k >= max{chi_l(T(G)), Delta(G) + 2},
where chi_l(T(G)) is the list chromatic number of T(G).

Definitions. The total graph T(G) has vertex set V(G) union E(G); two of its vertices
are adjacent when they are adjacent vertices of G, or edges of G sharing an endpoint, or
a vertex of G and an edge of G incident with it. A graph H is k-choosable if for every
assignment L of lists of k colours to the vertices there is a proper colouring taking
each vertex's colour from its list. It is equitably k-choosable (Kostochka, Pelsmajer,
West) if such a colouring can always be chosen so that every colour is used on at most
ceil(|V(H)| / k) vertices. The list chromatic number chi_l(H) is the least k such that H
is k-choosable, and k-choosability is monotone in k, so k >= chi_l(H) says exactly that H
is k-choosable.
-/

namespace OMA.S_arxiv_1803_07450

/-- The relation generating the total graph: vertex–vertex adjacency, vertex–edge
incidence, and edges sharing an endpoint. -/
def totalRel {V : Type} (G : SimpleGraph V) : V ⊕ G.edgeSet → V ⊕ G.edgeSet → Prop
  | Sum.inl u, Sum.inl v => G.Adj u v
  | Sum.inl v, Sum.inr e => v ∈ (e : Sym2 V)
  | Sum.inr _, Sum.inl _ => False
  | Sum.inr e, Sum.inr f => ∃ v : V, v ∈ (e : Sym2 V) ∧ v ∈ (f : Sym2 V)

/-- The total graph `T(G)`. -/
def totalGraph {V : Type} (G : SimpleGraph V) : SimpleGraph (V ⊕ G.edgeSet) :=
  SimpleGraph.fromRel (totalRel G)

/-- `H` is `k`-choosable. -/
def IsChoosable {W : Type} (H : SimpleGraph W) (k : ℕ) : Prop :=
  ∀ L : W → Finset ℕ, (∀ w, (L w).card = k) →
    ∃ c : W → ℕ, (∀ w, c w ∈ L w) ∧ ∀ a b, H.Adj a b → c a ≠ c b

/-- `H` is equitably `k`-choosable: every `k`-list assignment admits a proper list
colouring using each colour on at most `⌈|W| / k⌉` vertices. -/
def IsEquitablyChoosable {W : Type} (H : SimpleGraph W) (k : ℕ) : Prop :=
  ∀ L : W → Finset ℕ, (∀ w, (L w).card = k) →
    ∃ c : W → ℕ, (∀ w, c w ∈ L w) ∧ (∀ a b, H.Adj a b → c a ≠ c b) ∧
      ∀ col : ℕ, Set.ncard {w : W | c w = col} ≤ (Nat.card W + k - 1) / k

/-- Conjecture: for a finite simple graph `G` and `k ≥ max (χ_l(T(G)), Δ(G) + 2)`, the
total graph `T(G)` is equitably `k`-choosable. -/
theorem main : ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ),
    G.maxDegree + 2 ≤ k → IsChoosable (totalGraph G) k →
    IsEquitablyChoosable (totalGraph G) k := by
  sorry

end OMA.S_arxiv_1803_07450
