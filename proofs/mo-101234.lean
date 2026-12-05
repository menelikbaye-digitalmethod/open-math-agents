import OMAStatements.S_mo_101234
import Mathlib

open scoped Matrix
open Finset

theorem OMA.solution : type_of% @OMA.S_mo_101234.main := by
  constructor
  · intro n A v ρ hA hv hρ eig i j
    have rowSum (r) : ∑ k, A r k * v k = ρ*v r := congrFun eig r
    refine ⟨fun k => A j k*v k/(ρ*v j), fun k => div_pos (mul_pos (hA j k) (hv k)) (mul_pos hρ (hv j)), ?_, ?_⟩
    · rw [←sum_div,rowSum,div_self (mul_pos hρ (hv j)).ne']
    · have cancel (k) : A j k*v k/(ρ*v j)*(A i k/A j k) = A i k*v k/(ρ*v j) := by
        field_simp [(hA j k).ne']
      simp_rw [cancel]
      rw [←sum_div,rowSum]
      field_simp [hρ.ne']
  · intro ρ T hρ hT
    let v : Fin 2 → ℝ := ![1,T]
    have positive (i) : 0 < v i := by fin_cases i <;> simp [v] <;> linarith
    let A : Matrix (Fin 2) (Fin 2) ℝ := fun i _ => ρ*v i/(1+T)
    have denom : 0 < 1+T := by linarith
    have eigen (i) : ∑ k, A i k*v k = ρ*v i := by
      simp [A,Fin.sum_univ_two,v]
      field_simp
    refine ⟨A,v,fun i _ => div_pos (mul_pos hρ (positive i)) denom,positive,funext eigen,?_,rfl,rfl⟩
    ext i j
    change ∑ k, A i k*(ρ*v k/(1+T)) = ρ*(ρ*v i/(1+T))
    simp only [mul_div_assoc',←sum_div,mul_left_comm (A i _) ρ,←mul_sum,eigen]
