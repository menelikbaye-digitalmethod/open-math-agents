import OMAStatements.S_mo_237999

open Matrix in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_237999.main) := fun h => by
  let A : Matrix (Fin 2) (Fin 2) ℝ := !![1, -1; 0, 0]
  have b := h 2 A (fun i => by fin_cases i <;> simp [A])
    (fun i => by rw [Finset.sum_erase_eq_sub (Finset.mem_univ i)]; fin_cases i <;> norm_num [A])
    (by rintro ⟨R, D, S, -, hs, ht, hD, hA⟩
        have ⟨h0, h1⟩ := (by decide : ∀ T : Finset (Fin 2), T.Nonempty → T ≠ Finset.univ →
          ((0 : Fin 2) ∈ T ↔ (1 : Fin 2) ∉ T) ∧ ((1 : Fin 2) ∈ T ↔ (0 : Fin 2) ∉ T)) S hs ht
        have hD' : Dᵀ = D := by ext i j; fin_cases i <;> fin_cases j <;> simp [hD 0 1 h0, hD 1 0 h1]
        have := congrFun (congrFun (show Aᵀ = A by rw [hA, transpose_mul, transpose_mul, transpose_transpose, hD', Matrix.mul_assoc]) 0) 1
        simp [A] at this) ![1, 2]
  norm_num [A, dotProduct, mulVec] at b
