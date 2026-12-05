import OMAStatements.S_mo_381970

open OMA.S_mo_381970 Matrix in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_381970.main) := fun h => by
  let A (σ : Equiv.Perm (Fin 2)) := cyclicBlockMatrix 3 2 (fun _ => 3) (fun _ => 1) σ
  have hd (σ) (B : Matrix (Fin 6) (Fin 6) ℝ) (he : A σ = B.submatrix finProdFinEquiv finProdFinEquiv) : (A σ).det = B.det := by
    rw [he, det_submatrix_equiv_self]
  have d1 : (A 1).det = 400 := by
    rw [hd 1 !![3,0,1,0,1,0; 0,3,0,1,0,1; 1,0,3,0,1,0; 0,1,0,3,0,1; 1,0,1,0,3,0; 0,1,0,1,0,3] (by
      ext ⟨i, a⟩ ⟨j, b⟩; fin_cases i <;> fin_cases a <;> fin_cases j <;> fin_cases b <;> norm_num [A, cyclicBlockMatrix, submatrix, finProdFinEquiv])]
    eval_det
  have d2 : (A (Equiv.swap 0 1)).det = 320 := by
    rw [hd _ !![3,0,1,0,0,1; 0,3,0,1,1,0; 1,0,3,0,1,0; 0,1,0,3,0,1; 0,1,1,0,3,0; 1,0,0,1,0,3] (by
      ext ⟨i, a⟩ ⟨j, b⟩; fin_cases i <;> fin_cases a <;> fin_cases j <;> fin_cases b <;>
        norm_num [A, cyclicBlockMatrix, submatrix, finProdFinEquiv, Equiv.Perm.permMatrix, PEquiv.toMatrix, Equiv.swap_apply_def])]
    eval_det
  have ha := h 3 2 (by decide) (by decide) (by decide) (fun _ => 3) (fun _ => 1)
  change (∑ σ : Equiv.Perm (Fin 2), (A σ).det) / (Fintype.card (Equiv.Perm (Fin 2)) : ℝ) = (A 1).det at ha
  rw [show (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} by decide,
    Finset.sum_pair (by decide), d1, d2, show Fintype.card (Equiv.Perm (Fin 2)) = 2 by decide] at ha
  norm_num at ha
