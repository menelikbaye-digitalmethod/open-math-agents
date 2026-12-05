import OMAStatements.S_mo_359739
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_359739.main := by
  intro n
  induction n with
  | zero => simp [OMA.S_mo_359739.u]
  | succ k ih =>
    have h1 : (1:ℝ) ≤ OMA.S_mo_359739.u k := by
      have : (0:ℝ) ≤ (k:ℝ)/4 := by positivity
      linarith
    have h2 := Real.quadratic_le_exp_of_nonneg (x := OMA.S_mo_359739.u k) (by linarith)
    have h3 : OMA.S_mo_359739.u (k+1) = Real.exp (OMA.S_mo_359739.u k) - 1 := rfl
    rw [h3]
    push_cast
    nlinarith
