import Mathlib

namespace OMA.S_arxiv_2609_01367

/-- A group `G` acts faithfully on `Ω`. -/
def IsFaithfulAction (G Ω : Type) [Group G] [MulAction G Ω] : Prop :=
  ∀ g : G, (∀ x : Ω, g • x = x) → g = 1

/-- A group `G` acts primitively on `Ω`: the action is transitive and preserves no
nontrivial equivalence relation on `Ω`. -/
def IsPrimitiveAction (G Ω : Type) [Group G] [MulAction G Ω] : Prop :=
  (∀ x y : Ω, ∃ g : G, g • x = y) ∧
  ∀ r : Ω → Ω → Prop,
    Equivalence r →
    (∀ (g : G) (x y : Ω), r x y → r (g • x) (g • y)) →
    (∀ x y, r x y ↔ x = y) ∨ (∀ x y, r x y)

/-- A finite subset `S ⊆ Ω` is a base for the action of `G` on `Ω` if its pointwise
stabiliser is trivial. -/
def IsBase (G Ω : Type) [Group G] [MulAction G Ω] (S : Finset Ω) : Prop :=
  ∀ g : G, (∀ x ∈ S, g • x = x) → g = 1

/-- The base size of `G` acting on `Ω` equals `B`: there exists a base of cardinality `B`,
and every base has cardinality at least `B`. -/
def HasBaseSize (G Ω : Type) [Group G] [MulAction G Ω] (B : ℕ) : Prop :=
  (∃ S : Finset Ω, S.card = B ∧ IsBase G Ω S) ∧
  (∀ S : Finset Ω, IsBase G Ω S → B ≤ S.card)

/-- Two distinct points `x, y ∈ Ω` are adjacent in the generalised Saxl graph of `(G, Ω)`
at base size `B` if `{x, y}` is contained in some base of size `B`. -/
def SaxlAdj (G Ω : Type) [Group G] [MulAction G Ω] (B : ℕ) (x y : Ω) : Prop :=
  x ≠ y ∧ ∃ S : Finset Ω, S.card = B ∧ IsBase G Ω S ∧ x ∈ S ∧ y ∈ S

/-- Theorem 1.2 of Rizzoli and Thomas (arXiv:2609.01367):
For every integer `B ≥ 2` and every `N : ℕ`, there exists a finite faithful primitive
permutation group `G` on a finite set `Ω` of cardinality at least `N` with base size `B`
whose generalised Saxl graph contains two distinct nonadjacent vertices with no common
neighbour. -/
theorem main :
    ∀ B : ℕ, 2 ≤ B → ∀ N : ℕ,
      ∃ (Ω : Type) (_ : Fintype Ω) (G : Type) (_ : Group G) (_ : Fintype G) (_ : MulAction G Ω),
        N ≤ Fintype.card Ω ∧
        IsFaithfulAction G Ω ∧
        IsPrimitiveAction G Ω ∧
        HasBaseSize G Ω B ∧
        ∃ x y : Ω, x ≠ y ∧ ¬ SaxlAdj G Ω B x y ∧
          ∀ z : Ω, ¬ (SaxlAdj G Ω B x z ∧ SaxlAdj G Ω B y z) := by
  sorry

end OMA.S_arxiv_2609_01367
