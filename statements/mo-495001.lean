import Mathlib

/-!
# Congruence diagonalization of symmetric matrices of units over a local ring

Source: https://mathoverflow.net/questions/495001 (Serge the Toaster, CC BY-SA).
This states the affirmative answer to the first question. Here 2 is a unit,
equivalently its image in the residue field is nonzero. The entries of A,
not its determinant, are required to be units. The follow-up question about
sufficient conditions on the ring is not part of the statement.
-/

namespace OMA.S_mo_495001

/-- Can every symmetric matrix of units over a local ring with two invertible
be made diagonal by an invertible congruence? -/
theorem main :
    ∀ (R : Type) [CommRing R] [IsLocalRing R], IsUnit (2 : R) →
    ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) R),
      A.transpose = A → (∀ i j, IsUnit (A i j)) →
      ∃ P : Matrix (Fin n) (Fin n) R, IsUnit P ∧
        ∀ i j : Fin n, i ≠ j → (P * A * P.transpose) i j = 0 := by
  sorry

end OMA.S_mo_495001
