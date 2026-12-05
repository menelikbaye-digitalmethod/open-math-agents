import Mathlib

/-!
# MathOverflow 503589

Source: https://mathoverflow.net/questions/503589

Over a field `k`, is every faithfully flat algebra over `k[x, y]` a
filtered colimit of finitely presented flat `k[x, y]`-algebras?
-/

open CategoryTheory Limits MvPolynomial

namespace OMA.S_mo_503589

/-- A presentation of an `R`-algebra as a filtered colimit of finitely
presented flat `R`-algebras. -/
structure IndFppfPresentation (R A : Type) [CommRing R] [CommRing A] [Algebra R A] where
  J : Type
  category : Category J
  filtered : IsFiltered J
  F : J ⥤ CommAlgCat R
  finitePresentation_flat :
    letI := category
    ∀ j, Algebra.FinitePresentation R (F.obj j) ∧ Module.Flat R (F.obj j)
  isColim :
    letI := category
    Nonempty (colimit F ≅ CommAlgCat.of R A)

theorem main :
    ∀ (k A : Type) [Field k] [CommRing A]
      [Algebra (MvPolynomial (Fin 2) k) A]
      [Module.FaithfullyFlat (MvPolynomial (Fin 2) k) A],
      Nonempty (IndFppfPresentation (MvPolynomial (Fin 2) k) A) := by
  sorry

end OMA.S_mo_503589
