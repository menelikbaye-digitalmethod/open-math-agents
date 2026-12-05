import OMAStatements.S_mo_392545
import Mathlib
open scoped ContDiff
open OMA.S_mo_392545
private noncomputable def K (x : ℝ) : Mat := !![-x, -1; 1+x^2, x]
theorem OMA.solution : type_of% @OMA.S_mo_392545.main := by
  intro R hR f hf
  refine ⟨fun t r => K (t * deriv f r), ?_, ?_⟩
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [K] <;> fun_prop
  · intro r hr
    constructor
    · simp [K,std]
    intro t
    refine ⟨?_, ?_, ?_⟩
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [K, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply] <;> ring
    · intro v hv
      have hn : v 0 ≠ 0 ∨ v 1 ≠ 0 := by
        by_contra! h
        apply hv
        ext i
        fin_cases i <;> simp [h.1,h.2]
      simp [area,K,Matrix.mulVec, dotProduct,Fin.sum_univ_two]
      rcases hn with h|h
      · nlinarith [sq_pos_of_ne_zero h, sq_nonneg (t * deriv f r * v 0 + v 1)]
      · by_cases h0 : v 0 = 0
        · simp [h0]; positivity
        · nlinarith [sq_pos_of_ne_zero h0, sq_nonneg (t * deriv f r * v 0 + v 1)]
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [K,shear,Matrix.mul_apply,Fin.sum_univ_two] <;> ring
