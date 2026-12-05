import FormalConjectures.ErdosProblems.«701»

-- Credit: @Oceanswave

open Cardinal

namespace OMA.R_Erdos701_erdos_701_R1

/-- Lossless concrete combinatorial reduction of Erdős Problem #701 (Chvátal's Conjecture):
reduces from arbitrary nonempty `[Fintype X]`, `Set (Set X)`, `IsLowerSet`, `Set.Intersecting`,
and `Cardinal` inequalities to concrete full-support finite simplicial complexes
`F : Finset (Finset (Fin n))` (`n ≥ 1`, `{i} ∈ F` for all `i : Fin n`) and restricts the
competing intersecting subfamilies `G ⊆ F` to upward-closed intersecting subfamilies of `F`. -/
def H1 : Prop :=
  (∀ (n : ℕ), 1 ≤ n →
      ∀ (F : Finset (Finset (Fin n))),
        (∀ A ∈ F, ∀ B, B ⊆ A → B ∈ F) →
        (∀ i : Fin n, ({i} : Finset (Fin n)) ∈ F) →
        ∃ i : Fin n, ∀ G : Finset (Finset (Fin n)),
          G ⊆ F →
          (∀ A ∈ G, ∀ B ∈ G, (A ∩ B).Nonempty) →
          (∀ A ∈ G, ∀ B ∈ F, A ⊆ B → B ∈ G) →
          G.card ≤ (F.filter fun A => i ∈ A).card) →
  ∀ {X : Type} [Nonempty X] [Fintype X],
    ∀ (F : Set (Set X)), IsLowerSet F →
      ∃ x : X, ∀ᵉ (F' ⊆ F),
        F'.Intersecting →
          (#F' ≤ #{ A : Set X | A ∈ F ∧ x ∈ A })

/-- Chvátal's conjecture on full-support finite simplicial complexes over `Fin n` against upward-closed intersecting subfamilies. -/
def H2 : Prop :=
  ∀ (n : ℕ), 1 ≤ n →
    ∀ (F : Finset (Finset (Fin n))),
      (∀ A ∈ F, ∀ B, B ⊆ A → B ∈ F) →
      (∀ i : Fin n, ({i} : Finset (Fin n)) ∈ F) →
      ∃ i : Fin n, ∀ G : Finset (Finset (Fin n)),
        G ⊆ F →
        (∀ A ∈ G, ∀ B ∈ G, (A ∩ B).Nonempty) →
        (∀ A ∈ G, ∀ B ∈ F, A ⊆ B → B ∈ G) →
        G.card ≤ (F.filter fun A => i ∈ A).card

theorem main : H1 → H2 → type_of% @Erdos701.erdos_701 :=
  fun h1 h2 => h1 h2

end OMA.R_Erdos701_erdos_701_R1
