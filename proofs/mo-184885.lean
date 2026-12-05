import OMAStatements.S_mo_184885

open OMA.S_mo_184885

theorem OMA.solution : type_of% @OMA.S_mo_184885.main := by
  intro R _ ι A δ
  have cm (i j : ι) : A i * A j = A j * A i ↔
      diff (A i) * A j 0 1 = diff (A j) * A i 0 1 ∧
      diff (A i) * A j 1 0 = diff (A j) * A i 1 0 ∧
      A i 0 1 * A j 1 0 = A j 0 1 * A i 1 0 := by
    constructor
    · intro h
      have h₁ := congrFun (congrFun h 0) 1
      have h₂ := congrFun (congrFun h 1) 0
      have h₃ := congrFun (congrFun h 0) 0
      simp only [Matrix.mul_apply, Fin.sum_univ_two] at h₁ h₂ h₃
      dsimp [diff]
      exact ⟨by linear_combination h₁, by linear_combination -h₂, by linear_combination h₃⟩
    · rintro ⟨a,b,c⟩
      dsimp [diff] at a b
      ext u v
      fin_cases u <;> fin_cases v <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;>
        first | linear_combination a | linear_combination -b | linear_combination c | linear_combination -c
  have hd (i : ι) : (A i).det = (A i 1 1)^2 + A i 1 1 * diff (A i) - A i 0 1 * A i 1 0 := by
    rw [Matrix.det_fin_two, diff]; ring
  simp only [cm, hd]
