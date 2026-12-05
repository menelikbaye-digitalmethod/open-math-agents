import OMAStatements.S_mo_266235

-- Counterexample: counting measure on Fin 3, Y = R x R with the max norm, f = (0,0), (0,2), (1,1).
-- The mean (1/3, 1) gives 1 + 1 + 4/9 = 22/9, while y = (1, 1) gives 1 + 1 + 0 = 2.
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_266235.main) := fun h =>
  absurd (h _ (ℝ × ℝ) .count ![0, (0, 2), 1] .of_finite .of_discrete 1)
    (by norm_num [Fin.sum_univ_succ, Prod.norm_def])
