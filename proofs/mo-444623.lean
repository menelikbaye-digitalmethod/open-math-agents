import OMAStatements.S_mo_444623
import Mathlib
open CategoryTheory
noncomputable local instance : HasDerivedCategory (ModuleCat.{0} ℚ) :=
  HasDerivedCategory.standard _

theorem OMA.solution : type_of% @OMA.S_mo_444623.main := by
  have hb : Function.Bijective (algebraMap ℚ (Module.End ℚ ℚ)) := by
    constructor
    · exact (algebraMap ℚ _).injective
    · intro f
      refine ⟨f 1, ?_⟩
      ext
      change f 1 * 1 = f 1
      exact mul_one _
  let e₁ : ℚ ≃+* Module.End ℚ ℚ := RingEquiv.ofBijective _ hb
  let e₂ : ℚ ≃+* End (ModuleCat.of ℚ ℚ) :=
    e₁.trans (ModuleCat.endRingEquiv (ModuleCat.of ℚ ℚ)).symm
  let e₃ : ℚˣ ≃* Aut (ModuleCat.of ℚ ℚ) :=
    (Units.mapEquiv e₂.toMulEquiv).trans (Aut.unitsEndEquivAut _)
  let F := DerivedCategory.singleFunctor (ModuleCat.{0} ℚ) 0
  let e₄ : Aut (ModuleCat.of ℚ ℚ) ≃* Aut (F.obj (ModuleCat.of ℚ ℚ)) :=
    MulEquiv.ofBijective (F.mapAut _) (Functor.FullyFaithful.ofFullyFaithful F).isoEquiv.bijective
  let e := e₃.trans e₄
  refine ⟨⟨e⟩, e (-1), e 1, ?_⟩
  intro h
  have h' := e.injective h
  have hc := congrArg (fun z : ℚˣ => (z : ℚ)) h'
  norm_num at hc
