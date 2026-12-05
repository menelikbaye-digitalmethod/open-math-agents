import OMAStatements.S_mo_231913

open OMA.S_mo_231913 Matrix ComplexOrder

-- p = 3, d = 1, C 0 = 1 and C l = -1 otherwise; the all-ones vector gives 3 - 6 < 0.
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_231913.main) := fun h =>
  absurd ((h 3 1 (if · = 0 then 1 else -1) .one (fun _ => by split_ifs <;> simp_all)
    fun _ _ _ => by split_ifs <;> simp [hsNormSq]).dotProduct_mulVec_nonneg 1)
    (by norm_num [dotProduct, mulVec, blockToeplitz, Fintype.sum_prod_type, Fin.sum_univ_succ])
