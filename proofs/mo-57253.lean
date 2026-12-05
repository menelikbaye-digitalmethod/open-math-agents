import OMAStatements.S_mo_57253

open Matrix Polynomial
open scoped BigOperators

theorem OMA.solution : type_of% @OMA.S_mo_57253.main := by
  intro t d
  let a := -t - 1 - d
  let L : Matrix (Fin 3) (Fin 3) ℝ := !![1,0,0; d,1,0; a,1,1]
  let M : Matrix (Fin 3) (Fin 3) ℝ := !![1+d^2+a^2,d+a,a; d+a,2,1; a,1,1]
  have hM : Lᴴ * L = M := by
    ext i j
    change (∑ k : Fin 3, star (L k i) * L k j) = M i j
    fin_cases i <;> fin_cases j <;> simp [L, M, Fin.sum_univ_three] <;> ring
  refine ⟨M, ?_, ?_⟩
  · rw [← hM]
    exact PosDef.conjTranspose_mul_self L (mulVec_injective_of_det_ne_zero (by norm_num [L, det_fin_three, cons_val_two]))
  · rw [charpoly_fin_two]
    simp [M, a, trace_fin_two, det_fin_two, Fin.succAbove]
