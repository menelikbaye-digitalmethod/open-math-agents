import OMAStatements.S_mo_77390
import Mathlib

namespace OMA.P_mo_77390

open Matrix OMA.S_mo_77390

private theorem finish {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} {q z : Fin n → ℝ}
    (h : StepOneState M q ∅ z) : IsSolution M q z := by
  have hw : S_mo_77390.residual M q z = 0 := funext fun i => h.2.2 i (by simp)
  unfold IsSolution
  rw [hw]
  exact ⟨h.1, fun _ => le_rfl, by simp⟩

private theorem residual_example (z : Fin 3 → ℝ) :
    S_mo_77390.residual exampleMatrix exampleOffset z =
      ![60 * z 0 + 26 * z 1 + 37 * z 2 - 1,
        26 * z 0 + 36 * z 1 + 29 * z 2 - 1,
        37 * z 0 + 29 * z 1 + 30 * z 2 - 1] := by
  ext i
  fin_cases i <;>
    simp [S_mo_77390.residual, exampleMatrix, exampleOffset, Matrix.mulVec, dotProduct,
      Fin.sum_univ_three, Matrix.cons_val_two] <;>
    ring

private theorem example_posDef : exampleMatrix.PosDef := by
  apply Matrix.posDef_iff_dotProduct_mulVec.mpr
  constructor
  · change exampleMatrix.conjTranspose = exampleMatrix
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [exampleMatrix, Matrix.conjTranspose_apply]
  · intro x hx
    let p : ℝ := x 1 + (26 * x 0 + 29 * x 2) / 36
    let q : ℝ := x 2 + 578 * x 0 / 239
    have hexpr : star x ⬝ᵥ (exampleMatrix *ᵥ x) =
        36 * p ^ 2 + (239 / 36) * q ^ 2 + (572 / 239) * (x 0) ^ 2 := by
      simp [p, q, exampleMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      ring
    have hnonzero : x 0 ≠ 0 ∨ q ≠ 0 ∨ p ≠ 0 := by
      by_contra! h
      rcases h with ⟨hx0, hq, hp⟩
      have hx2 : x 2 = 0 := by simpa [q, hx0] using hq
      have hx1 : x 1 = 0 := by simpa [p, hx0, hx2] using hp
      apply hx
      funext i
      fin_cases i
      · exact hx0
      · exact hx1
      · exact hx2
    rw [hexpr]
    rcases hnonzero with h0 | hq | hp
    · nlinarith [sq_nonneg p, sq_nonneg q, sq_pos_of_ne_zero h0]
    · nlinarith [sq_nonneg p, sq_nonneg (x 0), sq_pos_of_ne_zero hq]
    · nlinarith [sq_nonneg q, sq_nonneg (x 0), sq_pos_of_ne_zero hp]

private theorem example_solution : IsSolution exampleMatrix exampleOffset examplePrimal := by
  have hw : S_mo_77390.residual exampleMatrix exampleOffset examplePrimal = ![46 / 239, 0, 0] := by
    rw [residual_example]
    ext i
    fin_cases i <;> norm_num [examplePrimal, Matrix.cons_val_two]
  unfold IsSolution
  rw [hw]
  refine ⟨?_, ?_, ?_⟩
  · intro i
    fin_cases i <;> norm_num [examplePrimal]
  · intro i
    fin_cases i <;> norm_num
  · norm_num [examplePrimal, dotProduct, Fin.sum_univ_three, Matrix.cons_val_two]

private theorem example_no_empty_basis :
    ¬ ∃ z, StepOneState exampleMatrix exampleOffset ∅ z := by
  rintro ⟨z, h⟩
  have h0 := h.2.2 0 (by simp)
  have h1 := h.2.2 1 (by simp)
  have h2 := h.2.2 2 (by simp)
  rw [residual_example] at h0 h1 h2
  simp [Matrix.cons_val_two] at h0 h1 h2
  have hz : 572 * z 0 + 46 = 0 := by
    linear_combination 239 * h0 + 293 * h1 - 578 * h2
  linarith [h.1 0]

end OMA.P_mo_77390

theorem OMA.solution : type_of% @OMA.S_mo_77390.main := by
  refine ⟨?_, OMA.P_mo_77390.example_posDef, OMA.P_mo_77390.example_solution,
    OMA.P_mo_77390.example_no_empty_basis⟩
  intro n M q z _ h
  exact OMA.P_mo_77390.finish h
