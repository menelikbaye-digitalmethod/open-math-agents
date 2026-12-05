import OMAStatements.S_mo_441498
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_441498.main := by
  intro a b c s hk hu
  dsimp only
  have eqn : (a*c^2+b*s^2)^2-(a*c^2+b*s^2)*(a+b)+((b-a)*c*s)^2+a*b=0 := by
    linear_combination (a^2*c^2+b^2*s^2-a*b)*(hu)
  have tr : a*c^2+b*s^2+(a*s^2+b*c^2)=a+b := by linear_combination (a+b)*hu
  refine ⟨by linarith only [eqn], ?_, eqn, ?_, ?_, ?_⟩
  · intro h
    linarith only [h, eqn, hk]
  · constructor
    · intro h
      have hf : (a*c^2+b*s^2)*(a*c^2+b*s^2-(a+b))=0 := by linarith only [eqn,h]
      rcases mul_eq_zero.mp hf with z|z
      · exact Or.inl z
      · right; linarith
    · rintro (h|h)
      · rw [h] at eqn; linarith
      · rw [h] at eqn; linarith
  · constructor <;> intro h <;> linarith
  · constructor <;> intro h <;> linarith
