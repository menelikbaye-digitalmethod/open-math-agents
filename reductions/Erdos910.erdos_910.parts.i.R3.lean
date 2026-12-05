import FormalConjectures.ErdosProblems.«910»

-- Reduction Erdos910.erdos_910.parts.i.R3 of Erdős Problem 910 — i
-- Credit: @aptimass
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_Erdos910_erdos_910_parts_i_R3

/-- The compact case: `X` is a nondegenerate continuum. -/
def H1 : Prop :=
  ∀ (n : ℕ) (X : Set (EuclideanSpace ℝ (Fin n))), IsConnected X → X.Nontrivial → IsCompact X →
    ∃ Y ⊆ X, IsConnected Y ∧ Y.Nontrivial ∧ ¬ Nonempty (Y ≃ₜ X)

/-- The continuum-free case: every compact connected subset of `X` is at most a point. -/
def H2 : Prop :=
  ∀ (n : ℕ) (X : Set (EuclideanSpace ℝ (Fin n))), IsConnected X → X.Nontrivial →
    (∀ K ⊆ X, IsCompact K → IsConnected K → K.Subsingleton) →
    ∃ Y ⊆ X, IsConnected Y ∧ Y.Nontrivial ∧ ¬ Nonempty (Y ≃ₜ X)

theorem main : H1 → H2 → type_of% @Erdos910.erdos_910.parts.i := by
  intro h1 h2 n X hX hXn
  by_cases hc : IsCompact X
  · exact h1 n X hX hXn hc
  by_cases hK : ∀ K ⊆ X, IsCompact K → IsConnected K → K.Subsingleton
  · exact h2 n X hX hXn hK
  push Not at hK
  obtain ⟨K, hKX, hKc, hKconn, hKn⟩ := hK
  refine ⟨K, hKX, hKconn, hKn, ?_⟩
  rintro ⟨e⟩
  apply hc
  rw [isCompact_iff_compactSpace] at hKc ⊢
  exact e.compactSpace

end OMA.R_Erdos910_erdos_910_parts_i_R3
