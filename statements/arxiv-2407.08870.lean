import Mathlib

namespace OMA.S_arxiv_2407_08870

open SimpleGraph

variable {V : Type*}

/-- Two distinct edges are adjacent when they share an end vertex. -/
def EdgesAdj (e f : Sym2 V) : Prop := e ≠ f ∧ ∃ v : V, v ∈ e ∧ v ∈ f

/-- A `1`-nearly edge independent set of `G`: a set `M ⊆ E(G)` containing exactly one pair of
adjacent edges. -/
def IsOneNearly (G : SimpleGraph V) (M : Finset (Sym2 V)) : Prop :=
  (∀ e ∈ M, e ∈ G.edgeSet) ∧
  ∃ e₁ ∈ M, ∃ e₂ ∈ M, EdgesAdj e₁ e₂ ∧
    ∀ e ∈ M, ∀ f ∈ M, EdgesAdj e f → (e = e₁ ∧ f = e₂) ∨ (e = e₂ ∧ f = e₁)

/-- The `1`-nearly edge independence number `α'₁(G)`: the maximum cardinality of a `1`-nearly
edge independent set of `G` (and `0` when `G` has none). -/
noncomputable def alpha1 (G : SimpleGraph V) : ℕ :=
  sSup {k : ℕ | ∃ M : Finset (Sym2 V), IsOneNearly G M ∧ M.card = k}

/-- `G` is faithful (Definition 2): `G` has a spanning forest isomorphic to
`P₃ ∪ ((n-3)/2) K₂` (`n` odd) or `P₃ ∪ ((n-4)/2) K₂ ∪ K₁` (`n` even), where `n = |V(G)|`.
Equivalently, `G` contains a path `a b c` together with `⌊(n-3)/2⌋` pairwise disjoint edges
avoiding `a, b, c`. -/
def IsFaithful [Fintype V] (G : SimpleGraph V) : Prop :=
  ∃ a b c : V, ∃ M : Finset (Sym2 V),
    G.Adj a b ∧ G.Adj b c ∧ a ≠ c ∧
    (∀ e ∈ M, e ∈ G.edgeSet) ∧
    (∀ e ∈ M, a ∉ e ∧ b ∉ e ∧ c ∉ e) ∧
    (∀ e ∈ M, ∀ f ∈ M, e ≠ f → ∀ v : V, v ∈ e → v ∉ f) ∧
    M.card = (Fintype.card V - 3) / 2

/-- Main results of Shozi, The 1-nearly edge independence number of a graph
(arXiv:2407.08870), for a finite simple graph `G` of order `n`:
1. Theorem 1: `α'₁(G) = 0` if and only if `G ≅ tK₂ ∪ (n-2t)K₁` for some `t ≥ 0`, i.e. every
   vertex has degree at most `1`.
2. Theorem 2: `α'₁(G) ≤ ⌊(n+1)/2⌋`, and for `n ≥ 3` equality holds if and only if `G` is
   faithful.
3. Theorem 3: if `n ≥ 3` and `G` is connected then `α'₁(G) ≥ 2`, with equality if and only if
   `G ∈ {C₃, C₄, D₄, K₄, U_{1,3}, P₄, K_{1,n-1}}`. These seven graphs are exactly the connected
   graphs of order `3` or `4` (`C₃` and `P₃ = K_{1,2}` of order `3`; `C₄`, `D₄`, `K₄`, `U_{1,3}`,
   `P₄` and `K_{1,3}` of order `4`) together with the stars `K_{1,n-1}`, so for connected `G` of
   order `n ≥ 3` the equality case reads: `n ≤ 4` or `G` is a star. -/
theorem main :
    (∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      alpha1 G = 0 ↔ ∀ v : V, G.degree v ≤ 1) ∧
    (∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V),
      alpha1 G ≤ (Fintype.card V + 1) / 2 ∧
      (3 ≤ Fintype.card V → (alpha1 G = (Fintype.card V + 1) / 2 ↔ IsFaithful G))) ∧
    (∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V),
      3 ≤ Fintype.card V → G.Connected →
      2 ≤ alpha1 G ∧
      (alpha1 G = 2 ↔ (Fintype.card V ≤ 4 ∨ ∃ r : V, G = starGraph r))) := by
  sorry

end OMA.S_arxiv_2407_08870
