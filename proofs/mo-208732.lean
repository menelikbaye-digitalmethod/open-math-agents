import OMAStatements.S_mo_208732

open OMA.S_mo_208732

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_208732.main) := by
  rintro ⟨extract, h⟩
  let e : Fin 2 → ℕ := ![2, 4]
  let e' : Fin 2 → ℕ := ![3, 3]
  have he : extract 2 (factorProduct 2 e 0) = e := h 2 e 0 (by decide)
    (by intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [e])
  have he' : extract 2 (factorProduct 2 e' 0) = e' := h 2 e' 0 (by decide)
    (by intro i j _; fin_cases i <;> fin_cases j <;> simp [e'])
  have hp : factorProduct 2 e 0 = factorProduct 2 e' 0 := by
    simp [factorProduct, Fin.prod_univ_two, e, e', ← pow_add]
  rw [hp, he'] at he
  have hz := congrFun he (0 : Fin 2)
  norm_num [e, e'] at hz
