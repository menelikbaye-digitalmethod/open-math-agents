import Mathlib

/-!
# Fundamental circuit characterization of matroid independence complexes

Source: https://mathoverflow.net/questions/317062

Credit: @max-otc

Claim: a pure simplicial complex Δ is the independence complex of a matroid iff for every facet F
and every vertex v not in F, there is a unique minimal non-face of Δ contained in F ∪ {v}.
Conventions: Δ is a set of finsets of a finite type α, containing ∅ and closed under subsets.
Every element of α is allowed as a vertex, and elements that are not vertices of Δ correspond to
loops. The matroid has ground set univ and Δ is its set of independent sets. Pure means all
facets have the same cardinality.
-/

namespace OMA.S_mo_317062

/-- `F` is a facet of the complex `Δ`: a maximal face. -/
def IsFacet {α : Type} (Δ : Set (Finset α)) (F : Finset α) : Prop :=
  F ∈ Δ ∧ ∀ G ∈ Δ, F ⊆ G → G = F

/-- `Δ` is pure: all facets have the same cardinality. -/
def IsPure {α : Type} (Δ : Set (Finset α)) : Prop :=
  ∀ F G : Finset α, IsFacet Δ F → IsFacet Δ G → F.card = G.card

/-- `G` is a minimal non-face of `Δ`: not a face, but all proper subsets are faces. -/
def IsMinNonface {α : Type} (Δ : Set (Finset α)) (G : Finset α) : Prop :=
  G ∉ Δ ∧ ∀ H : Finset α, H ⊂ G → H ∈ Δ

theorem main : ∀ (α : Type) [Fintype α] [DecidableEq α] (Δ : Set (Finset α)),
    ∅ ∈ Δ → (∀ s t : Finset α, s ∈ Δ → t ⊆ s → t ∈ Δ) → IsPure Δ →
    ((∃ M : Matroid α, M.E = Set.univ ∧ ∀ s : Finset α, s ∈ Δ ↔ M.Indep (s : Set α)) ↔
      (∀ F : Finset α, IsFacet Δ F → ∀ v : α, v ∉ F →
        ∃! G : Finset α, IsMinNonface Δ G ∧ G ⊆ insert v F)) := by
  sorry

end OMA.S_mo_317062
