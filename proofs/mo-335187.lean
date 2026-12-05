import OMAStatements.S_mo_335187
import Mathlib

namespace OMA.P_mo_335187

open scoped TensorProduct

private theorem exists_rational_lift
    {k L A B : Type*} [Field k] [IsSepClosed k] [Field L] [Algebra k L]
    [CommRing A] [CommRing B] [Algebra k A] [Algebra k B]
    (f : A →ₐ[k] B) (hf : f.toRingHom.Etale)
    (x : A →ₐ[k] k) (y : B →ₐ[k] L)
    (hy : y.comp f = (Algebra.ofId k L).comp x) :
    ∃ z : B →ₐ[k] k, z.comp f = x := by
  let : Algebra A k := x.toRingHom.toAlgebra
  let : Algebra A B := f.toRingHom.toAlgebra
  let : Algebra A L := ((algebraMap k L).comp x.toRingHom).toAlgebra
  let : IsScalarTower A k L := IsScalarTower.of_algebraMap_eq' rfl
  let : Algebra.Etale A B := hf.toAlgebra
  let yOverA : B →ₐ[A] L :=
    { y.toRingHom with commutes' := fun a => AlgHom.congr_fun hy a }
  -- The geometric lift gives a point on the étale fiber, so the fiber is nonempty.
  let geometricPoint : k ⊗[A] B →ₐ[k] L := AlgHom.liftEquiv A k B L yOverA
  have : Nontrivial (k ⊗[A] B) := geometricPoint.toRingHom.domain_nontrivial
  obtain ⟨m, hm⟩ := Ideal.exists_maximal (α := k ⊗[A] B)
  let := hm
  let := Ideal.Quotient.field m
  -- The residue field of this maximal ideal is separable over k, hence equals k.
  let residueIso : k ≃ₐ[k] ((k ⊗[A] B) ⧸ m) :=
    AlgEquiv.ofBijective (Algebra.ofId k _) (IsSepClosed.algebraMap_bijective k _)
  let point : k ⊗[A] B →ₐ[k] k :=
    residueIso.symm.toAlgHom.comp (Ideal.Quotient.mkₐ k m)
  let inclusion : B →ₐ[A] k ⊗[A] B := Algebra.TensorProduct.includeRight
  let lift : B →+* k := point.toRingHom.comp inclusion.toRingHom
  have lift_eq (a : A) : lift (f a) = x a := by
    change point (inclusion (algebraMap A B a)) = x a
    rw [inclusion.commutes, IsScalarTower.algebraMap_apply A k (k ⊗[A] B), point.commutes]
    change algebraMap k k (x a) = x a
    exact Algebra.algebraMap_self_apply (x a)
  let z : B →ₐ[k] k :=
    { lift with
      commutes' := fun c => by
        change lift (algebraMap k B c) = _
        rw [← f.commutes, lift_eq, x.commutes] }
  exact ⟨z, AlgHom.ext lift_eq⟩

end OMA.P_mo_335187

theorem OMA.solution : type_of% @OMA.S_mo_335187.main := by
  intro k _ _ n f hf hsurj x
  obtain ⟨y, hy⟩ := hsurj ((Algebra.ofId k (AlgebraicClosure k)).comp x)
  exact OMA.P_mo_335187.exists_rational_lift f hf x y hy
