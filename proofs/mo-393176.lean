import OMAStatements.S_mo_393176

open MvPolynomial

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_393176.main) := by
  intro h
  obtain ⟨a, ha⟩ := h 5 2 (by norm_num) (by norm_num) _ (IsHomogeneous.sum .univ _ _ fun i _ => (isHomogeneous_X ℂ i).pow 2)
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (LinearMap.ker_ne_bot_of_finrank_lt (f := Matrix.mulVecLin fun (p : Fin (OMA.S_mo_393176.count 5 2) × _) => a p.1 p.2) (by simp only [Module.finrank_fintype_fun_eq_card]; decide))
  have z t j : ∑ i, a t j i * v i = 0 := congrFun hv (t, j)
  have e (w : Fin 5 → ℂ) : ∑ i, w i ^ 2 = ∑ t, ∏ j, ∑ i, a t j i * w i := by
    simpa [OMA.S_mo_393176.linear] using congrArg (eval w) ha
  have k (w : Fin 5 → ℂ) : ∑ i, (v i + w i) ^ 2 = ∑ i, w i ^ 2 := by
    simp only [e, mul_add, Finset.sum_add_distrib, z, zero_add]
  refine hv0 (funext fun j => ?_)
  have h1 := k 0
  have h2 := k (Pi.single j 1)
  fin_cases j <;> simp [Fin.sum_univ_five] at h1 h2 ⊢ <;> linear_combination (h2 - h1) / 2
