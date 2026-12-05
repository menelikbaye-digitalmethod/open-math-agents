import OMAStatements.S_mo_342818
import Mathlib

open CategoryTheory Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_342818.main := by
  intro k hk
  refine ⟨Polynomial k, Polynomial k, k, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, AlgHom.id k _,
    aeval (0 : k), aeval (1 : k), ?_⟩
  intro he
  obtain ⟨i⟩ := Quotient.exact he
  have h := Discrete.eq_of_hom i.hom
  have hx := congrArg (fun q : Polynomial k →ₐ[k] k => q X) h
  simpa using hx
