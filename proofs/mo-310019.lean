import OMAStatements.S_mo_310019
import Mathlib

/-!
MathOverflow 310019. With a common certificate `P` the two Lyapunov matrices add up, and a sum of
positive definite matrices is positive definite. For the second part take
`A = [[-1, 3], [0, -1]]`, `B = [[-1, 0], [3, -1]]` with certificates `diag(1, 3)` and `diag(3, 1)`:
`A + B = [[-2, 3], [3, -2]]` fixes `v = (1, 1)`, and for any `R` the quadratic forms of `R` and of
`-((A + B)ᵀ R + R (A + B))` at `v` are `r` and `-2 r`, which cannot both be positive.
-/

namespace OMA.MO310019

/-- A real symmetric 2 x 2 matrix with positive corner and positive determinant is positive
definite. -/
lemma posDef_two (a b c : ℝ) (ha : 0 < a) (hdet : b ^ 2 < a * c) :
    (!![a, b; b, c] : Matrix (Fin 2) (Fin 2) ℝ).PosDef := by
  apply Matrix.PosDef.of_dotProduct_mulVec_pos
  · apply Matrix.IsHermitian.ext
    intro i j
    fin_cases i <;> fin_cases j <;> simp
  · intro x hx
    have hx' : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
      by_contra hcon
      push_neg at hcon
      apply hx
      ext i
      fin_cases i
      · simpa using hcon.1
      · simpa using hcon.2
    simp [dotProduct, Matrix.mulVec]
    rcases hx' with h | h
    · have h0 : 0 < x 0 ^ 2 := by positivity
      have hc : 0 < c := by nlinarith [sq_nonneg b]
      nlinarith [sq_nonneg (b * x 0 + c * x 1), mul_pos (sub_pos.mpr hdet) h0]
    · have h1 : 0 < x 1 ^ 2 := by positivity
      nlinarith [sq_nonneg (a * x 0 + b * x 1), mul_pos (sub_pos.mpr hdet) h1]

end OMA.MO310019

open OMA.S_mo_310019 OMA.MO310019 in
theorem OMA.solution : type_of% @OMA.S_mo_310019.main := by
  constructor
  · rintro n A B P ⟨hP, hA⟩ ⟨_, hB⟩
    refine ⟨hP, ?_⟩
    have e : -((A + B).transpose * P + P * (A + B)) =
        -(A.transpose * P + P * A) + -(B.transpose * P + P * B) := by
      rw [Matrix.transpose_add, Matrix.add_mul, Matrix.mul_add]
      abel
    rw [e]
    exact hA.add hB
  · refine ⟨!![-1, 3; 0, -1], !![-1, 0; 3, -1], !![1, 0; 0, 3], !![3, 0; 0, 1], ?_, ?_, ?_, ?_⟩
    · refine ⟨posDef_two 1 0 3 (by norm_num) (by norm_num), ?_⟩
      have e : -((!![-1, 3; 0, -1] : Matrix (Fin 2) (Fin 2) ℝ).transpose * !![1, 0; 0, 3] +
          !![1, 0; 0, 3] * !![-1, 3; 0, -1]) = !![2, -3; -3, 6] := by
        ext i j
        fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
      rw [e]
      exact posDef_two 2 (-3) 6 (by norm_num) (by norm_num)
    · refine ⟨posDef_two 3 0 1 (by norm_num) (by norm_num), ?_⟩
      have e : -((!![-1, 0; 3, -1] : Matrix (Fin 2) (Fin 2) ℝ).transpose * !![3, 0; 0, 1] +
          !![3, 0; 0, 1] * !![-1, 0; 3, -1]) = !![6, -3; -3, 2] := by
        ext i j
        fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
      rw [e]
      exact posDef_two 6 (-3) 2 (by norm_num) (by norm_num)
    · refine ⟨![1, 1], ?_, ?_⟩
      · intro h
        have := congrFun h 0
        simp at this
      · ext i
        fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> norm_num
    · rintro ⟨R, hR, hN⟩
      have hv : (![1, 1] : Fin 2 → ℝ) ≠ 0 := by
        intro h
        have := congrFun h 0
        simp at this
      have h1 := hR.dotProduct_mulVec_pos hv
      have h2 := hN.dotProduct_mulVec_pos hv
      simp [dotProduct, Matrix.mulVec, Matrix.mul_apply, Fin.sum_univ_two] at h1 h2
      linarith
