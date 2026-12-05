import Mathlib

namespace OMA.S_arxiv_2012_13070

universe u v

/-- The induced subgraph on `S` is nonempty and connected and has no cut vertex. -/
def HasNoCutVertex {V : Type u} (G : SimpleGraph V) (S : Set V) : Prop :=
  S.Nonempty ∧ (G.induce S).Preconnected ∧
    ∀ x ∈ S, (G.induce (S \ {x})).Preconnected

/-- A block is a maximal connected subgraph without a cut vertex,
specified by its vertex set. -/
def IsBlock {V : Type u} (G : SimpleGraph V) (S : Set V) : Prop :=
  HasNoCutVertex G S ∧
    ∀ T : Set V, S ⊆ T → HasNoCutVertex G T → T ⊆ S

/-- A family of vertex-disjoint minor models, each given by its branch sets. -/
def HasDisjointMinorModels {V : Type u} {W : Type v} (G : SimpleGraph V)
    (H : SimpleGraph W) (I : Type) : Prop :=
  ∃ B : I → V → Set W,
    (∀ i x, (B i x).Nonempty ∧ (H.induce (B i x)).Preconnected) ∧
    (∀ i, ∀ ⦃x y : V⦄, x ≠ y → Disjoint (B i x) (B i y)) ∧
    (∀ i, ∀ ⦃x y : V⦄, G.Adj x y →
      ∃ a ∈ B i x, ∃ b ∈ B i y, H.Adj a b) ∧
    (∀ ⦃i j : I⦄, i ≠ j → ∀ x y, Disjoint (B i x) (B j y))

/-- Conjecture 9.1 of Bowler et al. Local finiteness, connectivity, and
finiteness of all blocks imply ubiquity with respect to the minor relation.
Source: https://arxiv.org/html/2012.13070v2 -/
theorem main :
    ∀ {V : Type u} (G : SimpleGraph V), G.Connected →
      (∀ x, (G.neighborSet x).Finite) →
      (∀ S : Set V, IsBlock G S → S.Finite) →
      ∀ {W : Type v} (H : SimpleGraph W),
        (∀ n : ℕ, HasDisjointMinorModels G H (Fin n)) →
        HasDisjointMinorModels G H ℕ := by
  sorry

end OMA.S_arxiv_2012_13070
