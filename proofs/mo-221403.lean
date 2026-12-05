import OMAStatements.S_mo_221403
import Mathlib
open CategoryTheory CategoryTheory.Limits OMA.S_mo_221403

theorem OMA.solution : type_of% @OMA.S_mo_221403.main := by
  intro h
  let A : Alg := ⟨ModuleCat.of ℚ ℚ, 0⟩
  let B : Alg := ⟨ModuleCat.of ℚ ℚ, LinearMap.id⟩
  let f : Hom (⊥_ Alg) A := initial.to A
  let g : Hom (⊥_ Alg) B := initial.to B
  have he := LinearMap.congr_fun (f.property.symm.trans g.property) (1 : ℚ)
  norm_num [A,B] at he
