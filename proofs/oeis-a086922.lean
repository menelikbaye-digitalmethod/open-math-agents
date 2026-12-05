import OMAStatements.S_oeis_a086922

open OMA.S_oeis_a086922

-- Original refutation and witness: @SulkBash (#73800).
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a086922.main) := by
  intro h
  have e := (h 3 (by decide)).2.2.2.2.1
  norm_num at e
  let W : Fin 3 → Fin 3 → Bool := ![![true, true, false], ![false, false, false], ![true, true, false]]
  have : Nonempty {A : Fin 3 → Fin 3 → Bool // ones A = 4 ∧ toMatrix A * toMatrix A = toMatrix A} := by
    refine ⟨⟨W, by decide, ?_⟩⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp [toMatrix, W, Matrix.mul_apply, Fin.sum_univ_three]
  have : 0 < m 3 4 := Nat.card_pos
  omega
