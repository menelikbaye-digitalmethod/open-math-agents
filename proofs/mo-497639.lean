import OMAStatements.S_mo_497639
import Mathlib

open Matrix

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_497639.main) := by
  intro h
  let A : Matrix (Fin 3) (Fin 3) ℚ := !![1, 0, 0; 0, 0, (1/2 : ℚ); 0, (1/2 : ℚ), 0]
  have ha : OMA.S_mo_497639.IntegralForm A := by
    refine ⟨?_, ?_, ?_⟩
    · ext i j
      fin_cases i <;> fin_cases j <;> rfl
    · intro i
      fin_cases i
      · exact ⟨1, rfl⟩
      · exact ⟨0, rfl⟩
      · exact ⟨0, rfl⟩
    · intro i j _
      fin_cases i <;> fin_cases j <;> first
      | exact ⟨0, by change 2 * (0 : ℚ) = _; norm_num⟩
      | exact ⟨1, by change 2 * (1/2 : ℚ) = _; norm_num⟩
      | exact ⟨2, by change 2 * (1 : ℚ) = _; norm_num⟩
  obtain ⟨z, hz⟩ := (h A A ha ha).1.2.1 0
  have hc : A.adjugate 0 0 = -(1/4 : ℚ) := by
    dsimp [A]
    rw [adjugate_apply]
    simp only [det_fin_three]
    simp [Matrix.updateRow, Function.update, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  rw [hc] at hz
  have hh : ((4 * z : ℤ) : ℚ) = -1 := by push_cast; linarith
  have hi : 4 * z = -1 := by exact_mod_cast hh
  omega
