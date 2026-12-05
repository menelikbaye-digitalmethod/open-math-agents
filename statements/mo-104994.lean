import Mathlib

namespace OMA.S_mo_104994

/-- If a product belongs to the square of the ideal, one factor belongs to the ideal. -/
def DetectsSquare {R : Type} [CommRing R] (I : Ideal R) : Prop :=
  ∀ a b : R, a * b ∈ I ^ 2 → a ∈ I ∨ b ∈ I

/-- Detection forces the radical of a proper ideal to be prime. In a Dedekind
 domain it is equivalent to being a positive power of a prime ideal. -/
theorem main :
    (∀ (R : Type) [CommRing R] (I : Ideal R), I ≠ ⊤ →
      DetectsSquare I → I.radical.IsPrime) ∧
    (∀ (R : Type) [CommRing R] [IsDedekindDomain R] (I : Ideal R),
      I ≠ ⊥ → I ≠ ⊤ →
      (DetectsSquare I ↔ ∃ (P : Ideal R) (n : ℕ), P.IsPrime ∧ 0 < n ∧ I = P ^ n)) := by
  sorry

end OMA.S_mo_104994
