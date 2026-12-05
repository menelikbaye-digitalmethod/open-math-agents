import OMAStatements.S_mo_186726
import Mathlib
open OMA.S_mo_186726
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_186726.main) := by
  intro h
  let q : Q := ![0,-1,0,0,1,0]
  have H : vertexLine q := by
    intro x
    constructor
    · intro e
      have a := congrFun e 0
      have b := congrFun e 1
      have c := congrFun e 2
      simp [grad,q] at a b c
      funext i
      fin_cases i <;> simp [*]
    · rintro rfl
      simp [grad,q] <;> rfl
  have R : resolvedTransverse q := by
    intro i x hi hx
    by_contra! hn
    simp [form,q] at hx
    have aux : ∀ j, j ≠ i → grad q x j = 0 := hn
    fin_cases i
    · have a := aux 2 (by decide)
      simp [grad,q] at a
      simp_all
    · have a := aux 0 (by decide)
      have b := aux 2 (by decide)
      simp [grad,q] at a b
      simp_all
    · have a := aux 0 (by decide)
      simp [grad,q] at a
      simp_all
  have F := (h q H).mpr R (0 : V) 1 (Or.inr one_ne_zero) (by simp [form])
  exact F ((H 0).mpr rfl)
