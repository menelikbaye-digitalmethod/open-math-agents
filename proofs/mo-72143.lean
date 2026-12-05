import OMAStatements.S_mo_72143
import Mathlib

open Matrix

private def mat (b : ℂ) : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, b]
private def probeVec : Fin 2 → ℂ := ![0, 1]

private lemma det_mat (b : ℂ) : (mat b).det = -1 := by
  simp [mat, Matrix.det_fin_two]

private lemma shift_mat (b : ℂ) : mat b + (2 : ℂ) • 1 = !![2, 1; 1, b+2] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [mat]

private lemma act (b : ℂ) : (mat b)⁻¹.mulVec probeVec = ![1,0] := by
  ext i
  fin_cases i <;> norm_num [mat, probeVec, Matrix.inv_def, Matrix.det_fin_two,
    Matrix.adjugate_fin_two, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_72143.main) := by
  intro h
  obtain ⟨F, hF⟩ := h 2
  have h0 := hF (mat 0) 2 probeVec (by simp [det_mat]) (by norm_num [shift_mat, Matrix.det_fin_two])
  have h1 := hF (mat 1) 2 probeVec (by simp [det_mat]) (by norm_num [shift_mat, Matrix.det_fin_two])
  rw [act] at h0 h1
  have hc := congrFun (h0.trans h1.symm) 0
  norm_num [shift_mat, probeVec, Matrix.inv_def, Matrix.det_fin_two, Matrix.adjugate_fin_two,
    Matrix.mulVec, dotProduct, Fin.sum_univ_two] at hc
