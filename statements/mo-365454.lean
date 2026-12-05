import Mathlib

/-!
# MathOverflow 365454

Source: https://mathoverflow.net/questions/365454

The group algebra functor `k[•]`, from groups to algebras, is left
adjoint to taking units. Viewed as landing in Hopf algebras, the same
functor is still a left adjoint: it is left adjoint to the functor
sending a Hopf algebra to its group of group-like elements (this was
pointed out in the comments, and is standard). The remaining open
question is whether this Hopf algebra functor is also a *right*
adjoint.
-/

open CategoryTheory MonoidAlgebra

namespace OMA.S_mo_365454

universe u

/-- The group Hopf algebra functor `G ↦ k[G]`. -/
noncomputable def groupHopfAlgebra (k : Type u) [Field k] :
    GrpCat.{u} ⥤ HopfAlgCat.{u} k where
  obj G := HopfAlgCat.of k (MonoidAlgebra k G)
  map f := HopfAlgCat.ofHom (mapDomainBialgHom k f.hom)
  map_id G := by
    ext
    simp [mapDomainBialgHom_id]
  map_comp f g := by
    ext
    simp [mapDomainBialgHom_comp]

/-- Is the group Hopf algebra functor `G ↦ k[G]` a right adjoint? -/
theorem main :
    ∀ (k : Type u) [Field k], (groupHopfAlgebra k).IsRightAdjoint := by
  sorry

end OMA.S_mo_365454
