import OMAStatements.S_mo_55909
import Mathlib

open OMA.S_mo_55909

theorem OMA.solution : type_of% @OMA.S_mo_55909.main := by
  classical
  intro A _ _ F _ _
  have h (n : ℤ) : ∃ g : Symbol F n →ₗ[ℝ] F n,
      (principalSymbol F n).comp g = LinearMap.id :=
    (principalSymbol F n).exists_rightInverse_of_surjective
      (LinearMap.range_eq_top.mpr (lowerOrder F n).mkQ_surjective)
  choose g hg using h
  refine ⟨⟨g, ?_⟩⟩
  intro n x
  exact LinearMap.congr_fun (hg n) x
