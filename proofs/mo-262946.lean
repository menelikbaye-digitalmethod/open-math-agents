import OMAStatements.S_mo_262946
import Mathlib

open scoped TensorProduct
open Polynomial

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_262946.main) := by
  intro h
  letI : Algebra (Polynomial ℤ) ℤ := (evalRingHom (0 : ℤ)).toAlgebra
  haveI : IsScalarTower ℤ (Polynomial ℤ) ℤ := IsScalarTower.of_algebraMap_eq' (by ext; simp)
  obtain ⟨d, hd⟩ := h ℤ (Polynomial ℤ) ℤ ℤ
  have hx := hd (X : Polynomial ℤ)
  have hz := hd (0 : Polynomial ℤ)
  have he : algebraMap (Polynomial ℤ) ℤ (X : Polynomial ℤ) = 0 := by change eval 0 X = 0; simp
  rw [he] at hx
  simp only [map_zero, TensorProduct.tmul_zero] at hz
  rw [hz] at hx
  have e := congrArg (fun z => TensorProduct.rid (Polynomial ℤ) ℤ (LinearMap.baseChange ℤ (derivative' (R := ℤ)).liftKaehlerDifferential z)) hx
  simp only [map_zero] at e
  rw [LinearMap.baseChange_tmul (derivative' (R := ℤ)).liftKaehlerDifferential (1 : ℤ), Derivation.liftKaehlerDifferential_comp_D, derivative'_apply, derivative_X, TensorProduct.rid_tmul, one_smul] at e
  exact zero_ne_one e
