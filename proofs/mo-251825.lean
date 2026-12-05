import OMAStatements.S_mo_251825

open Matrix OMA.S_mo_251825

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_251825.main) := by
  intro h
  let A : Matrix (Fin 2) (Fin 1) ℝ := fun i _ => if i = 0 then 1 else 0
  have hA : A.transpose * A = 1 := by
    ext i j
    fin_cases i
    fin_cases j
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply]
    norm_num [A]
  have hp := h 2 1 (by decide) A hA (fun _ => 1) (by norm_num) 2 1 (by norm_num) (by norm_num)
  have hh := hp.diag_pos (i := 0)
  simp only [T, Matrix.sub_apply, Matrix.inv_subsingleton, Matrix.mul_apply,
    Matrix.transpose_apply, Fin.sum_univ_two, Fin.sum_univ_one, Matrix.diagonal_apply,
    Ring.inverse_eq_inv] at hh
  norm_num [A] at hh
