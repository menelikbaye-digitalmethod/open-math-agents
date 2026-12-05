import Mathlib
namespace OMA.S_mo_334241

theorem main : ∀ {R : Type*} [CommRing R] (I : Ideal R) (h : R),
      {x : R | x ∈ I ∧ Ideal.Quotient.mk (Ideal.span ({h} : Set R)) x = 0} =
        {x : R | ∃ y : R, y ∈ I.colon ({h} : Set R) ∧ x = h * y} := by
  sorry

end OMA.S_mo_334241
