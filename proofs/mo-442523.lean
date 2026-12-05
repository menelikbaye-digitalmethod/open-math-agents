import OMAStatements.S_mo_442523

open Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_442523.main := by
  intro a b N L ε ha hb hε
  refine ⟨C a + C b * X, fun x => ?_, fun j hj => ?_, ?_⟩
  · simpa using hε
  · have hj0 : j ≠ 0 := by omega
    have hj1 : j ≠ 1 := by omega
    rw [coeff_add, coeff_C, if_neg hj0, coeff_C_mul_X]
    simp [hj1]
  · rw [Finset.sum_range_succ, Finset.sum_range_succ]
    simp [coeff_add, coeff_C_mul_X, add_comm]
    linarith
