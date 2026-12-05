import OMAStatements.S_mo_342774

/-!
Proof of mo-342774.
Credit: @yhay81

Write `S = ∑ j, ‖y_j‖`. Each term of the proposed objective equals
`(‖y_i‖ / S) * √(‖c‖ ^ 2 + S ^ 2)`, so the proposed value is `√(‖c‖ ^ 2 + S ^ 2)`. For any
admissible `x`, `‖c‖ ≤ ∑ i, ‖x_i‖`, and the triangle inequality for the planar vectors
`(‖x_i‖, ‖y_i‖)` (as complex numbers) gives
`√((∑ i, ‖x_i‖) ^ 2 + S ^ 2) ≤ ∑ i, √(‖x_i‖ ^ 2 + ‖y_i‖ ^ 2)`.
-/

namespace OMA.P342774

theorem minkowski {n : ℕ} (a b : Fin n → ℝ) :
    √((∑ i, a i) ^ 2 + (∑ i, b i) ^ 2) ≤ ∑ i, √(a i ^ 2 + b i ^ 2) := by
  have h := norm_sum_le (Finset.univ : Finset (Fin n)) (fun i => (⟨a i, b i⟩ : ℂ))
  simp only [Complex.norm_eq_sqrt_sq_add_sq, Complex.re_sum, Complex.im_sum] at h
  exact h

theorem term {k l : ℕ} (S : ℝ) (hS : 0 < S) (c : EuclideanSpace ℝ (Fin k))
    (y : EuclideanSpace ℝ (Fin l)) :
    √(‖(‖y‖ / S) • c‖ ^ 2 + ‖y‖ ^ 2) = ‖y‖ / S * √(‖c‖ ^ 2 + S ^ 2) := by
  have ht : 0 ≤ ‖y‖ / S := div_nonneg (norm_nonneg _) hS.le
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht]
  rw [show ‖y‖ / S * √(‖c‖ ^ 2 + S ^ 2) = √((‖y‖ / S) ^ 2 * (‖c‖ ^ 2 + S ^ 2)) by
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq ht]]
  congr 1
  field_simp

end OMA.P342774

open OMA.P342774 in
theorem OMA.solution : type_of% @OMA.S_mo_342774.main := by
  intro n k l y c hS
  set S := ∑ j, ‖y j‖ with hSdef
  refine ⟨?_, fun x hx => ?_⟩
  · rw [← Finset.sum_smul, ← Finset.sum_div, div_self hS.ne', one_smul]
  · simp_rw [term S hS c]
    rw [← Finset.sum_mul, ← Finset.sum_div, div_self hS.ne', one_mul]
    calc √(‖c‖ ^ 2 + S ^ 2) ≤ √((∑ i, ‖x i‖) ^ 2 + S ^ 2) := by
          gcongr
          rw [← hx]
          exact norm_sum_le _ _
      _ ≤ ∑ i, √(‖x i‖ ^ 2 + ‖y i‖ ^ 2) := minkowski _ _
