import Mathlib

namespace OMA.S_mo_299311

/--
MathOverflow 299311, "Reflexive Operator Algebra" (https://mathoverflow.net/questions/299311).

It is known that a C*-algebra is finite-dimensional if (and only if) it is reflexive as a Banach
space. For operator algebras (norm-closed subalgebras of the bounded operators on a Hilbert
space) the asker asks: "Is an operator algebra finite-dimensional if it is reflexive as a Banach
space?"

Translation choices: an operator algebra is a norm-closed `ℂ`-subspace `A` of `H →L[ℂ] H`
closed under composition (not necessarily unital or self-adjoint); "reflexive" means the
canonical embedding `A → A**` (`NormedSpace.inclusionInDoubleDual`) is surjective.
-/
theorem main :
    ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      (A : Submodule ℂ (H →L[ℂ] H)),
      (∀ x ∈ A, ∀ y ∈ A, x * y ∈ A) → IsClosed (A : Set (H →L[ℂ] H)) →
      Function.Surjective (NormedSpace.inclusionInDoubleDual ℂ A) →
      FiniteDimensional ℂ A := by
  sorry

end OMA.S_mo_299311
