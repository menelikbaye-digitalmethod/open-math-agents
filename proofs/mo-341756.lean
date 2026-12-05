import OMAStatements.S_mo_341756
import Mathlib

open scoped TensorProduct
open OMA.S_mo_341756

lemma evalAlg_push_aux {O R S : Type*} [CommRing O] [CommRing R] [CommRing S]
    (h : O →+* R) (f : R →+* S) (z : O ⊗[ℤ] R) :
    evalAlg (f.comp h) (pushAlg O f z) = f (evalAlg h z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | tmul o r =>
    show f (h o) * f r = f (h o * r)
    rw [map_mul]
  | add a b ha hb => simp only [map_add, ha, hb]

theorem OMA.solution : type_of% @OMA.S_mo_341756.main := by
  intro F _ _ _ _ ι k _ O
  let r : (F ≃ₐ[ℚ] F) → (O →+* O) := fun g =>
    RingHom.codRestrict (g.toRingEquiv.toRingHom.comp O.val.toRingHom) O (fun x => by
      have h : IsIntegral ℤ (x : F) := x.2
      show IsIntegral ℤ (g (x : F))
      exact h.map g.toRingEquiv.toRingHom.toIntAlgHom)
  refine ⟨fun R _ i => MonoidHom.mk' (fun x => ∏ g : F ≃ₐ[ℚ] F,
      (Units.map (evalAlg (i.comp (r g))).toRingHom.toMonoidHom x) ^ k (ι.comp (g : F →ₐ[ℚ] F)))
      (fun a b => by simp only [map_mul, mul_zpow, Finset.prod_mul_distrib]), ?_, ?_⟩
  · intro R S _ _ i f x
    show (∏ g : F ≃ₐ[ℚ] F,
        (Units.map (evalAlg ((f.comp i).comp (r g))).toRingHom.toMonoidHom
          (Units.map (pushAlg O f).toRingHom.toMonoidHom x)) ^ k (ι.comp (g : F →ₐ[ℚ] F)))
      = Units.map f.toMonoidHom (∏ g : F ≃ₐ[ℚ] F,
        (Units.map (evalAlg (i.comp (r g))).toRingHom.toMonoidHom x) ^ k (ι.comp (g : F →ₐ[ℚ] F)))
    rw [map_prod]
    refine Finset.prod_congr rfl (fun g _ => ?_)
    rw [map_zpow]
    congr 1
    exact Units.ext (evalAlg_push_aux (i.comp (r g)) f x.val)
  · intro R _ j x
    have hb : Function.Bijective (fun g : F ≃ₐ[ℚ] F => ι.comp (g : F →ₐ[ℚ] F)) := by
      constructor
      · intro a b h
        exact AlgEquiv.ext fun y => ι.toRingHom.injective (DFunLike.congr_fun h y)
      · intro σ
        letI := ι.toRingHom.toAlgebra
        haveI : IsScalarTower ℚ F ℝ :=
          IsScalarTower.of_algebraMap_eq (fun q => (ι.commutes q).symm)
        exact ⟨AlgEquiv.ofBijective (σ.restrictNormal F)
            (Algebra.IsAlgebraic.algHom_bijective _),
          AlgHom.ext fun y => σ.restrictNormal_commutes F y⟩
    letI : Fintype (F →ₐ[ℚ] ℝ) := Fintype.ofBijective _ hb
    rw [finprod_eq_prod_of_fintype]
    show (∏ g : F ≃ₐ[ℚ] F,
        (Units.map (evalAlg (((j.comp ι.toRingHom).comp O.val.toRingHom).comp (r g))).toRingHom.toMonoidHom
          x) ^ k (ι.comp (g : F →ₐ[ℚ] F))) = _
    exact Fintype.prod_bijective _ hb _ _ (fun g => rfl)
