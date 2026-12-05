import OMAStatements.S_mo_88182

open CategoryTheory AlgebraicGeometry TensorProduct
open scoped TensorProduct Pointwise

theorem OMA.solution : type_of% @OMA.S_mo_88182.main := by
  intro X Y f x
  letI := (f.stalkMap x).hom.toAlgebra
  let A := X.presheaf.stalk x
  let D := KaehlerDifferential (Y.presheaf.stalk (f x)) A
  let K := CommRingCat.of (A ⧸ IsLocalRing.maximalIdeal A)
  let V := ModuleCat.of K ((A ⧸ IsLocalRing.maximalIdeal A) ⊗[A] D)
  exact ⟨(tilde.isoTop (R := K) V).symm.toLinearEquiv.rank_eq,
    ⟨quotTensorEquivQuotSMul D (IsLocalRing.maximalIdeal A)⟩⟩
