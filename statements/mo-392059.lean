import Mathlib

namespace OMA.S_mo_392059

abbrev Operators (X : Type) [NormedAddCommGroup X] [NormedSpace ℂ X] := X →L[ℂ] X

def IsLeftIdeal {A : Type} [Ring A] [Module ℂ A] (L : Submodule ℂ A) : Prop :=
  ∀ a b : A, b ∈ L → a * b ∈ L

def IsClosedMaximalLeftIdeal {A : Type} [Ring A] [Module ℂ A] [TopologicalSpace A]
    (L : Submodule ℂ A) : Prop :=
  IsClosed (L : Set A) ∧ IsLeftIdeal L ∧ L ≠ ⊤ ∧
    ∀ M : Submodule ℂ A, IsLeftIdeal M → L < M → M = ⊤

/-- MathOverflow 392059. Does an operator algebra on a nonzero reflexive
complex Banach space have a unital, norm-closed reflexive subalgebra whose
closed maximal left ideals all have infinite codimension? -/
theorem main :
    ∃ (X : Type) (_ : NormedAddCommGroup X) (_ : NormedSpace ℂ X),
      Nontrivial X ∧ CompleteSpace X ∧
        Function.Surjective (NormedSpace.inclusionInDoubleDual ℂ X) ∧
        ∃ A : Subalgebra ℂ (Operators X),
          IsClosed (A : Set (Operators X)) ∧
          Function.Surjective (NormedSpace.inclusionInDoubleDual ℂ A) ∧
          ∀ L : Submodule ℂ A, IsClosedMaximalLeftIdeal L → ¬ FiniteDimensional ℂ (A ⧸ L) := by
  sorry

end OMA.S_mo_392059
