import Mathlib

/-!
# On well-dominated direct, Cartesian and strong product graphs

Source: https://arxiv.org/abs/2105.09797

Credit: @marcusbuffett

A set `D` of vertices of a graph `G` is dominating if every vertex is in `D` or adjacent to a
vertex of `D`. It is a minimal dominating set if no proper subset of `D` is dominating. The graph
`G` is well-dominated if each minimal dominating set of `G` is a minimum dominating set, that is,
has cardinality at most that of every dominating set.

The strong product `G ⊠ H` has vertex set `V(G) × V(H)`; distinct vertices `(g, h)` and
`(g', h')` are adjacent when `g = g'` or `g g' ∈ E(G)`, and `h = h'` or `h h' ∈ E(H)`.

The abstract states two results on strong products, which this file formalizes:
1. if a strong product is well-dominated, then both of its factors are well-dominated;
2. when one of the factors of a strong product is a complete graph, the other factor being
   well-dominated is also a sufficient condition for the product to be well-dominated.

Conventions: graphs are finite simple graphs with nonempty vertex sets (the source works with
finite graphs; an empty factor would make the product empty). In (2) the complete graph is
`K_n` with `n ≥ 1`, placed as the first factor (the strong product is symmetric up to
isomorphism).
-/

namespace OMA.S_arxiv_2105_09797

/-- `D` dominates `G`: every vertex is in `D` or adjacent to a vertex of `D`. -/
def IsDominating {V : Type} (G : SimpleGraph V) (D : Finset V) : Prop :=
  ∀ v : V, ∃ u ∈ D, v = u ∨ G.Adj u v

/-- `D` is a minimal dominating set: it is dominating and no proper subset is dominating. -/
def IsMinimalDominating {V : Type} (G : SimpleGraph V) (D : Finset V) : Prop :=
  IsDominating G D ∧ ∀ D' : Finset V, D' ⊂ D → ¬ IsDominating G D'

/-- `G` is well-dominated: each minimal dominating set is a minimum dominating set. -/
def WellDominated {V : Type} (G : SimpleGraph V) : Prop :=
  ∀ D : Finset V, IsMinimalDominating G D → ∀ D' : Finset V, IsDominating G D' →
    D.card ≤ D'.card

/-- The strong product of two simple graphs. -/
def strongProd {V W : Type} (G : SimpleGraph V) (H : SimpleGraph W) : SimpleGraph (V × W) where
  Adj x y := x ≠ y ∧ (x.1 = y.1 ∨ G.Adj x.1 y.1) ∧ (x.2 = y.2 ∨ H.Adj x.2 y.2)
  symm := ⟨fun _ _ ⟨hne, h1, h2⟩ =>
    ⟨hne.symm, h1.elim (fun h => Or.inl h.symm) (fun h => Or.inr h.symm),
      h2.elim (fun h => Or.inl h.symm) (fun h => Or.inr h.symm)⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

theorem main :
    (∀ (V W : Type) [Fintype V] [DecidableEq V] [Nonempty V]
        [Fintype W] [DecidableEq W] [Nonempty W] (G : SimpleGraph V) (H : SimpleGraph W),
        WellDominated (strongProd G H) → WellDominated G ∧ WellDominated H) ∧
    (∀ (n : ℕ), 0 < n → ∀ (W : Type) [Fintype W] [DecidableEq W] [Nonempty W]
        (H : SimpleGraph W),
        WellDominated H → WellDominated (strongProd (⊤ : SimpleGraph (Fin n)) H)) := by
  sorry

end OMA.S_arxiv_2105_09797
