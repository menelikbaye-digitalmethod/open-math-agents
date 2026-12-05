import OMAStatements.S_mo_92250
import Mathlib
open OMA.S_mo_92250

theorem OMA.solution : type_of% @OMA.S_mo_92250.main := by
  intro a b c d hn
  constructor
  · rintro ⟨rfl,rfl,x,y,u,v,hxy,huv,h₁,h₂,h₃,h₄⟩
    simp only [zero_mul, add_zero, zero_add, mul_eq_zero] at h₁ h₂
    tauto
  · rintro (⟨rfl,hb,rfl,rfl⟩ | ⟨rfl,rfl,hc,rfl⟩)
    · refine ⟨rfl,rfl,0,1,1,0,?_⟩
      simp
    · refine ⟨rfl,rfl,1,0,0,1,?_⟩
      simp
