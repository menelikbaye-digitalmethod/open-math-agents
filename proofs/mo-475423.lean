import OMAStatements.S_mo_475423

open OMA.S_mo_475423

theorem OMA.solution : type_of% @OMA.S_mo_475423.main := by
  intro h
  have hp : ∀ i j, 0 < (CoxeterMatrix.A 2).M i j := by
    intro i j
    fin_cases i <;> fin_cases j <;> decide
  have he := congrFun (h (Fin 2) (CoxeterMatrix.A 2) hp 0 ![0,1]) 0
  norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_two, adjacency, reflect, CoxeterMatrix.A,
    Matrix.of_apply] at he
