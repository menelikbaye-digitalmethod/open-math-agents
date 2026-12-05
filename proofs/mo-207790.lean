import OMAStatements.S_mo_207790
import Mathlib
open OMA.S_mo_207790
theorem OMA.solution : type_of% @OMA.S_mo_207790.main := by
  constructor
  · intro x h
    have a := h ![0,1,0,0]
    have b := h ![1,0,0,0]
    have c := h ![0,0,0,1]
    have d := h ![0,0,1,0]
    simp [form] at a b c d
    funext i
    fin_cases i <;> simp_all
  · let l : W →ₗ[ℂ] ℂ :=
      (LinearMap.proj 0 : W →ₗ[ℂ] ℂ) + (LinearMap.proj 5 : W →ₗ[ℂ] ℂ)
    have hl (p : W) : l p = p 0 + p 5 := rfl
    refine ⟨l, ?_, ?_⟩
    · intro h
      have e := hl ![1,0,0,0,0,0]
      rw [h] at e
      have ez : (![(1 : ℂ),0,0,0,0,0] : W) 5 = 0 := by rfl
      rw [ez] at e
      norm_num at e
    · ext p
      constructor
      · rintro ⟨hn,x,y,rfl,h⟩
        refine ⟨⟨hn,x,y,rfl⟩, ?_⟩
        change l (pl x y) = 0
        have e := h 1 0 0 1
        simp at e
        rw [hl]
        change minor x y 0 1 + minor x y 2 3 = 0
        unfold form at e
        unfold minor
        linear_combination e
      · rintro ⟨⟨hn,x,y,rfl⟩,h⟩
        change l (pl x y) = 0 at h
        rw [hl] at h
        change minor x y 0 1 + minor x y 2 3 = 0 at h
        unfold minor at h
        refine ⟨hn,x,y,rfl,?_⟩
        intro a b c d
        simp [form,smul_eq_mul]
        linear_combination (a*d-b*c)*h
