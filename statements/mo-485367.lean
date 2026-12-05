import Mathlib

/-! # Translating the Hadwiger number to a clique number
Source: https://mathoverflow.net/questions/485367
-/

namespace OMA.S_mo_485367

/-- Nonempty vertex sets inducing connected subgraphs. -/
def BranchSet {V : Type*} (G : SimpleGraph V) :=
  {s : Set V // s.Nonempty ∧ (G.induce s).Connected}

/-- The graph of connected vertex sets, with disjointness required for adjacency. -/
def hadwigerGraph {V : Type*} (G : SimpleGraph V) : SimpleGraph (BranchSet G) where
  Adj s t := Disjoint s.1 t.1 ∧ ∃ x ∈ s.1, ∃ y ∈ t.1, G.Adj x y
  symm := by
    constructor
    rintro s t ⟨h, x, hx, y, hy, hxy⟩
    exact ⟨h.symm, y, hy, x, hx, hxy.symm⟩
  loopless := by
    constructor
    intro s h
    obtain ⟨x, hx⟩ := s.2.1
    exact (Set.disjoint_left.mp h.1 hx hx).elim

/-- A minor in its branch-set formulation. -/
def BranchMinor {U V : Type*} (H : SimpleGraph U) (G : SimpleGraph V) : Prop :=
  ∃ W : U → Set V,
    (∀ i, (W i).Nonempty ∧ (G.induce (W i)).Connected) ∧
    (∀ ⦃i j⦄, i ≠ j → Disjoint (W i) (W j)) ∧
    (∀ ⦃i j⦄, H.Adj i j → ∃ x ∈ W i, ∃ y ∈ W j, G.Adj x y)

theorem main :
    (∀ {U V : Type} (H : SimpleGraph U) (G : SimpleGraph V),
      BranchMinor H G → ∃ f : U ↪ BranchSet G,
        ∀ ⦃i j⦄, H.Adj i j → (hadwigerGraph G).Adj (f i) (f j)) ∧
    (∀ {V : Type} [Finite V] (G : SimpleGraph V) (n : ℕ),
      BranchMinor (⊤ : SimpleGraph (Fin n)) G ↔
        ∃ C : Finset (BranchSet G), C.card = n ∧ (hadwigerGraph G).IsClique (C : Set (BranchSet G))) := by
  sorry

end OMA.S_mo_485367
