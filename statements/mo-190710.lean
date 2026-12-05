import Mathlib

/-! # What are the possible approximations for ideals?
https://mathoverflow.net/questions/190710

Two constructions: bounds from a controlled ideal product, and bounds for the
annihilator of a square presentation using just its determinant. The latter
annihilator is expressed by the condition that all columns of a scalar identity
matrix belong to the image of the presentation matrix.
-/

namespace OMA.S_mo_190710

theorem main :
    (∀ {R : Type*} [CommRing R] (A J K B : Ideal R),
      A ≤ J → J * K ≤ B →
      A ⊔ J * K ≤ J ∧ J ≤ B.colon (K : Set R)) ∧
    (∀ {R : Type*} [CommRing R] {n : ℕ} (M : Matrix (Fin n) (Fin n) R),
      let D := Ideal.span ({M.det} : Set R)
      ∀ r : R, (r ∈ D → ∃ C : Matrix (Fin n) (Fin n) R, M * C = r • 1) ∧
        ((∃ C : Matrix (Fin n) (Fin n) R, M * C = r • 1) → r ^ n ∈ D)) := by
  sorry

end OMA.S_mo_190710
