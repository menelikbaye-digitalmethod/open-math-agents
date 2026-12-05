import OMAStatements.S_mo_316028

-- Problem: mo-316028 (statement written in this run, statements/mo-316028.lean)
-- Credit: @julianibarz

open TensorProduct

namespace OMA.S_mo_316028

section

variable {R A P M : Type*} [CommRing R] [CommRing A] [Algebra R A]
  [AddCommGroup P] [Module R P] [Module A P] [IsScalarTower R A P]
  [AddCommGroup M] [Module R M] [Module A M] [IsScalarTower R A M]

lemma tensor_injective_of_surjective_algebraMap
    (hs : Function.Surjective (algebraMap R A)) [Module.Flat A M]
    (f : P →ₗ[A] M) (hf : Function.Injective f) :
    Function.Injective ((f.restrictScalars R).rTensor M) := by
  let _ : CompatibleSMul R A P M := CompatibleSMul.of_algebraMap_surjective P M hs
  let _ : CompatibleSMul R A M M := CompatibleSMul.of_algebraMap_surjective M M hs
  let eP := TensorProduct.equivOfCompatibleSMul R A A P M
  let eM := TensorProduct.equivOfCompatibleSMul R A A M M
  let fR := AlgebraTensorModule.rTensor R M f
  have hcomm :
      fR.comp eP.toLinearMap = eM.toLinearMap.comp (f.rTensor M) := by
    apply TensorProduct.ext'
    intro p m
    rfl
  have hinj : Function.Injective (fR.comp eP.toLinearMap) := by
    rw [hcomm]
    exact eM.injective.comp (Module.Flat.rTensor_preserves_injective_linearMap f hf)
  exact (EquivLike.injective_comp eP fR).mp hinj

end

end OMA.S_mo_316028

theorem OMA.solution : type_of% @OMA.S_mo_316028.main := by
  constructor
  · intro R _ I M _ _ _ _ hflat
    let _ : Module.Flat (R ⧸ I) M := hflat
    intro N _ _ f hf
    apply (LinearMap.rTensor_injective_iff_subtype (M := M) hf (LinearEquiv.refl R M)).mpr
    let P := Submodule.orderIsoOfAlgebraMapSurjective
      (M := M) (Ideal.Quotient.mk_surjective (I := I))
    let Q := P.symm (LinearMap.range ((LinearEquiv.refl R M).toLinearMap.comp f))
    exact OMA.S_mo_316028.tensor_injective_of_surjective_algebraMap (R := R)
      (Ideal.Quotient.mk_surjective (I := I)) Q.subtype Q.subtype_injective
  · intro R _ M _ _ h ⟨φ, hφ⟩
    apply Module.Flat.iff_rTensor_injective'.mpr
    intro I
    let f := φ.comp I.subtype
    let e := LinearEquiv.ofInjective f (hφ.comp I.subtype_injective)
    have hcomp : f = (LinearMap.range f).subtype.comp e.toLinearMap := rfl
    have hft : Function.Injective (f.rTensor M) := by
      rw [hcomp, LinearMap.rTensor_comp]
      exact (h _ _ (LinearMap.range f).subtype_injective).comp (e.rTensor M).injective
    exact Function.Injective.of_comp (f := φ.rTensor M) (by
      simpa only [f, LinearMap.rTensor_comp, LinearMap.coe_comp] using hft)
