import OMAStatements.S_mo_356324
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_356324.main := by
  intro n w α z
  dsimp
  have hdiag :
      (1 - z • Matrix.diagonal (fun i : Fin n => α ^ (w i))) =
        Matrix.diagonal (fun i : Fin n => 1 - z * α ^ (w i)) := by
    ext i j
    by_cases hij : i = j
    · subst j
      simp [smul_eq_mul]
    · simp [Matrix.diagonal, hij]
  rw [hdiag, Matrix.det_diagonal]
