import OMAStatements.S_mo_476317
import Mathlib

/-!
In a rigid category `- ⊗ X` is right adjoint to `- ⊗ ᘁX` (`tensorRightAdjunction (ᘁX) X`), so it
preserves kernels: `ker d ⊗ X ≅ ker (d ▷ X)`, compatibly with the inclusions. Precomposing
`d ▷ X` with the isomorphism `λ⁻¹ : X ≅ 𝟙 ⊗ X` does not change the kernel (`kernelIsIsoComp`).
-/

open OMA.S_mo_476317
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory

theorem OMA.solution : type_of% @OMA.S_mo_476317.main := by
  intro C _ _ _ _ _ U D X _ i _ d h
  haveI : (tensorRight X).IsRightAdjoint := (tensorRightAdjunction (ᘁX) X).isRightAdjoint
  haveI : (tensorRight X).IsLeftAdjoint := (tensorRightAdjunction X (Xᘁ)).isLeftAdjoint
  refine ⟨PreservesKernel.iso (tensorRight X) d ≪≫ (kernelIsIsoComp (λ_ X).inv (d ▷ X)).symm, ?_⟩
  simp only [h, Iso.trans_hom, Iso.symm_hom, kernelIsIsoComp_inv, Category.assoc, kernel.lift_ι,
    PreservesKernel.iso_hom]
  rw [← Category.assoc]
  erw [kernelComparison_comp_ι]
  simp
