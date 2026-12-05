import OMAStatements.S_mse_2304557

-- Credit: @Genbox

open OMA.S_mse_2304557

private theorem entry_eq (i j : Fin 8) :
    entry i j = if i.val + j.val = 2 ∨ i.val + j.val = 6 ∨
      i.val + j.val = 7 ∨ i.val + j.val = 14 then 1 else 0 := by
  unfold entry
  fin_cases i <;> fin_cases j <;> decide +kernel

theorem OMA.solution : type_of% @OMA.S_mse_2304557.main := by
  intro x hx
  have h : x ^ 2 = x + 1 := by
    have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)
    rcases hx with rfl | rfl <;> nlinarith
  let v : Fin 8 → ℝ := ![-x, x, 0, 1, x-1, 1, 0, -1-x]
  refine ⟨v, ?_, ?_⟩
  · intro hv
    have hv3 := congrFun hv (3 : Fin 8)
    change (1 : ℝ) = 0 at hv3
    exact one_ne_zero hv3
  · funext i
    fin_cases i <;>
      simp [v, matrix, Matrix.mulVec_apply_eq_sum, Fin.sum_univ_succ, entry_eq, Pi.smul_apply] <;>
      nlinarith only [h]
