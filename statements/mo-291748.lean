import Mathlib

/-!
# A special type of ideals

Source: https://mathoverflow.net/questions/291748
Credit: @marcusbuffett

The question asks about the ideals with the star property for arbitrary sums.
They are exactly the principal ideals whose generator has a proper ideal of
nondivisors (the set of elements that do not divide the generator).
-/

namespace OMA.S_mo_291748

universe u

/-- The indexed version of the star property, including the empty family. -/
def StarProperty {R : Type u} [CommRing R] (I : Ideal R) : Prop :=
  ∀ {A : Type u} (J : A → Ideal R), I ≤ ⨆ i, J i → ∃ i, I ≤ J i

theorem main : ∀ {R : Type u} [CommRing R] (I : Ideal R),
    StarProperty I ↔
      ∃ x : R, I = Ideal.span {x} ∧
        ∃ M : Ideal R, (M : Set R) = {a | ¬ a ∣ x} ∧ M ≠ ⊤ := by
  sorry

end OMA.S_mo_291748
