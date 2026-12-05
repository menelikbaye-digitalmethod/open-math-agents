import Mathlib

namespace OMA.S_arxiv_2611_18541

universe u v

/-- The universal property of the free lattice on a specified generator map. -/
def IsFreeOn {X : Type v} {L : Type u} [Lattice L] (gen : X → L) : Prop :=
  ∀ (A : Type u) [Lattice A] (assign : X → A),
    ∃! extend : LatticeHom L A, ∀ x, extend (gen x) = assign x

/-- Dean's problem, Theorem H of DeMeo and Freese. -/
theorem main :
    ∀ (X L F : Type u) [Lattice L] [Lattice F] (gen : X → L) (three : Fin 3 → F),
      IsFreeOn gen → IsFreeOn three →
        ¬ ∃ chain : ℕ → Sublattice L,
          StrictMono chain ∧ ∀ k, Nonempty (↥(chain k) ≃o F) := by
  sorry

end OMA.S_arxiv_2611_18541
