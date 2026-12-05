import OMAStatements.S_mo_412537
import Mathlib

namespace OMA.W282_412537

noncomputable def refl (v : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j => 2 * v i * v j / (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) - if i = j then 1 else 0

lemma refl_mem (v : Fin 3 → ℝ) (hv : v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 ≠ 0) :
    refl v ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
  rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff]
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [refl, Matrix.mul_apply, Fin.sum_univ_three] <;>
      field_simp <;> ring
  · rw [Matrix.det_fin_three]
    simp [refl]
    field_simp
    ring

lemma refl_apply (v x : Fin 3 → ℝ) (hv : v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 ≠ 0)
    (hvx : v 0 * x 0 + v 1 * x 1 + v 2 * x 2 = 0) : (refl v).mulVec x = -x := by
  ext i
  fin_cases i <;>
    simp [refl, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;>
    field_simp
  · linear_combination (2 * v 0) * hvx
  · linear_combination (2 * v 1) * hvx
  · linear_combination (2 * v 2) * hvx

lemma exists_v (x : Fin 3 → ℝ) : ∃ v : Fin 3 → ℝ, v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 ≠ 0 ∧
    v 0 * x 0 + v 1 * x 1 + v 2 * x 2 = 0 := by
  by_cases h : x 0 = 0 ∧ x 1 = 0
  · refine ⟨![1, 0, 0], ?_, ?_⟩ <;> simp [h.1]
  · refine ⟨![x 1, -x 0, 0], ?_, ?_⟩
    · simp
      intro h'
      apply h
      constructor <;> nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
    · simp; ring

end OMA.W282_412537

theorem OMA.solution : type_of% @OMA.S_mo_412537.main := by
  intro S hS A hA x hx
  have hdet : A.det = 1 ∨ A.det = -1 := by
    have h := hA
    rw [Matrix.mem_orthogonalGroup_iff] at h
    have := congrArg Matrix.det h
    rw [Matrix.det_mul, Matrix.det_one, Matrix.det_transpose] at this
    have h2 : (A.det - 1) * (A.det + 1) = 0 := by nlinarith
    rcases mul_eq_zero.mp h2 with h3 | h3
    · left; linarith
    · right; linarith
  rcases hdet with h1 | h1
  · exact hS A (Matrix.mem_specialOrthogonalGroup_iff.mpr ⟨hA, h1⟩) x hx
  · obtain ⟨v, hv, hvx⟩ := OMA.W282_412537.exists_v x
    have hneg : -x ∈ S := by
      rw [← OMA.W282_412537.refl_apply v x hv hvx]
      exact hS _ (OMA.W282_412537.refl_mem v hv) x hx
    have hA' : -A ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
      rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff]
      refine ⟨?_, ?_⟩
      · have h := hA
        rw [Matrix.mem_orthogonalGroup_iff] at h
        rw [Matrix.transpose_neg, neg_mul_neg]
        exact h
      · rw [Matrix.det_neg, h1]; simp; norm_num
    have := hS _ hA' (-x) hneg
    simpa [Matrix.neg_mulVec, Matrix.mulVec_neg] using this
