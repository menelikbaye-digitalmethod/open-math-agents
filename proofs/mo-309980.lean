import OMAStatements.S_mo_309980
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_309980.main) := by
  intro h
  have key := h 3 !![0, 0, 3; 3, 0, 2; 3, 1, 0]
    (by intro i j; fin_cases i <;> fin_cases j <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by simp [Matrix.det_fin_three])
  have hx : ∃ x : Fin 3 → ℝ, (∀ i, 0 ≤ x i) ∧
      (!![0, 0, 3; 3, 0, 2; 3, 1, 0] : Matrix (Fin 3) (Fin 3) ℝ).mulVec x = fun _ => 1 := by
    refine ⟨![1/9, 2/3, 1/3], ?_, ?_⟩
    · intro i; fin_cases i <;> norm_num
    · funext i
      fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> norm_num
  apply key.mp hx
  refine ⟨![-1/2, 3/2, 0], ?_, ?_⟩
  · simp [Fin.sum_univ_three]; norm_num
  · intro i
    fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> norm_num
