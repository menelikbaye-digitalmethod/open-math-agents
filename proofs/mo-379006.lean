import OMAStatements.S_mo_379006

open OMA.S_mo_379006

theorem OMA.solution : type_of% @OMA.S_mo_379006.main := by
  refine ⟨by simp [A, Matrix.det_fin_three], ?_⟩
  rintro ⟨σ,L,D,U,ld,lo,ud,up,⟨d02,d20,_⟩,eq⟩
  have entries (i j : Fin 3) : (L*D*U) i j = A (σ i) (σ j) := by
    rw [← eq,Matrix.transpose_permMatrix,PEquiv.mul_toMatrix_apply]
    exact PEquiv.toMatrix_mul_apply σ.toPEquiv i (σ j) A
  have cycle (i j k : Fin 3) (a : i≠j) (b : i≠k) (c : j≠k) :
      A i i=0 ∧ ((A j i=0 ∧ A k i=1) ∨ (A i j=0 ∧ A i k=1)) := by
    fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all [A]
  obtain ⟨diag, cases⟩ := cycle (σ 0) (σ 1) (σ 2)
    (σ.injective.ne (by decide)) (σ.injective.ne (by decide)) (σ.injective.ne (by decide))
  have e0 := entries 0 0
  have a := entries 0 1
  have b := entries 0 2
  have c := entries 1 0
  have d := entries 2 0
  simp [Matrix.mul_apply,Fin.sum_univ_three,ld,ud,lo,up,diag,d02,d20] at e0 a b c d
  rcases cases with pair | pair <;> simp_all
