import Mathlib

namespace OMA.S_mo_97104

/-- Perturbing finitely many ideal generators modulo the square of their ideal gives equality on a principal open containing the whole original zero locus. Its defining element can be chosen nonzero unless the original ideal is the unit ideal and the perturbed ideal is zero. This applies in particular to polynomial rings over a field. -/
theorem main :
    ∀ (A : Type*) [CommRing A] [IsDomain A] (m : ℕ) (f g : Fin m → A),
      let I := Ideal.span (Set.range f)
      let J := Ideal.span (Set.range g)
      (∀ i, f i - g i ∈ I ^ 2) →
      ∃ r : A, r - 1 ∈ I ∧ (I ≠ ⊤ ∨ J ≠ ⊥ → r ≠ 0) ∧
        I.map (algebraMap A (Localization.Away r)) =
          J.map (algebraMap A (Localization.Away r)) := by sorry

end OMA.S_mo_97104
