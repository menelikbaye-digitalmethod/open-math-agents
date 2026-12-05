import Mathlib

namespace OMA.S_arxiv_2104_08257

variable {E : Type*} [DecidableEq E]

/-- Ordinary rank on a finite ground type. -/
noncomputable def rank {α : Type*} [Finite α] (M : Matroid α) (X : Set α) : ℕ :=
  (M.eRk X).toNat

/-- The circuits of the restriction to X, indexed by finite subsets of E. -/
def circuitsIn (M : Matroid E) (X : Finset E) : Set (Finset E) :=
  {C | M.IsCircuit (C : Set E) ∧ C ⊆ X}

def covered (F : Finset (Finset E)) : Finset E := F.biUnion id

/-- A perfect family of circuits in the sense of Walsh's Theorem 2. -/
def Perfect [Finite E] (M : Matroid E) (F : Finset (Finset E)) : Prop :=
  (∀ C ∈ F, M.IsCircuit (C : Set E)) ∧
  rank M (covered F) + F.card = (covered F).card ∧
  ∀ C ∈ F, ¬ C ⊆ covered (F.erase C)

/-- The flat characterization of a lift on the same ground set. -/
def IsLift (K M : Matroid E) : Prop :=
  K.E = M.E ∧ ∀ X : Set E, M.IsFlat X → K.IsFlat X

/-- Walsh's conjecture. Use the ground set itself as the finite type E.
The permutation allows an arbitrary matroid isomorphism with the constructed lift. -/
theorem main : ∀ (E : Type) [Fintype E] [DecidableEq E] (M K : Matroid E),
    M.E = Set.univ → IsLift K M →
    ∃ (N : Matroid (Finset E)) (σ : E ≃ E),
      N.E = {C : Finset E | M.IsCircuit (C : Set E)} ∧
      (∀ F, Perfect M F → circuitsIn M (covered F) ⊆ N.closure (F : Set (Finset E))) ∧
      ∀ X : Finset E, rank K (X.map σ.toEmbedding) = rank M X + rank N (circuitsIn M X) := by
  sorry

end OMA.S_arxiv_2104_08257
