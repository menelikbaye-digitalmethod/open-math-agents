import OMAStatements.S_mo_454926
import Mathlib
open CategoryTheory CategoryTheory.Limits HomologicalComplex

theorem OMA.solution : type_of% @OMA.S_mo_454926.main := by
  intro h
  let C := (single (ModuleCat ℝ) (ComplexShape.up ℤ) 1).obj (ModuleCat.of ℝ ℝ)
  obtain ⟨n, ⟨e⟩⟩ := h C
  have hz := isZero_single_obj_X (ComplexShape.up ℤ) 0
    (ModuleCat.of ℝ (Fin n → ℝ)) 1 (by decide)
  have hf : e.hom.f 1 = 0 := hz.eq_of_tgt _ _
  have he := e.homotopyHomInvId.comm 1
  simp [C, hf] at he
  have hzC : IsZero (C.X 1) := (IsZero.iff_id_eq_zero _).2 he.symm
  have hzR := hzC.of_iso (singleObjXSelf (ComplexShape.up ℤ) 1 (ModuleCat.of ℝ ℝ)).symm
  exact one_ne_zero ((ModuleCat.isZero_iff_subsingleton.mp hzR).elim (1 : ℝ) 0)
