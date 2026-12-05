import OMAStatements.S_mo_283285
import Mathlib

/-!
`n = 2`, `A = [[0,1],[1,0]]`, `B = I/2`, `C = [[0,2],[2,0]]`, `D = [[0,-2],[-2,0]]`. All are
tridiagonal Toeplitz, `A`, `C`, `D` are polynomials in the swap and `B` is scalar, so the
required pairs commute; `C` and `D` both have characteristic polynomial `x² - 4`. The block
matrices have characteristic polynomials `(x - 3/2)² (x + 3/2)²` and
`(x² + x - 7/4)(x² - x - 7/4)`, with largest real roots `3/2` and `(1 + 2√2)/2`.
-/

open OMA.S_mo_283285

namespace PF6_283285

def A : Square 2 := !![0, 1; 1, 0]
noncomputable def B : Square 2 := !![1/2, 0; 0, 1/2]
def C : Square 2 := !![0, 2; 2, 0]
def D : Square 2 := !![0, -2; -2, 0]

theorem tt (d u : ℝ) : TridiagonalToeplitz (!![d, u; u, d] : Square 2) :=
  ⟨d, u, u, fun i j => by fin_cases i <;> fin_cases j <;> simp⟩

theorem block_eq (P Q R : Square 2) :
    block P Q R = !![P 0 0, P 0 1, Q 0 0, Q 0 1;
                     P 1 0, P 1 1, Q 1 0, Q 1 1;
                     -Q 0 0, -Q 0 1, R 0 0, R 0 1;
                     -Q 1 0, -Q 1 1, R 1 0, R 1 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

theorem detAt4 (M : Square (2 + 2)) (x : ℝ) : detAt M x =
    (x • (1 : Square 4) - M).det := rfl

theorem charC (x : ℝ) : detAt (block A B C) x = (x - 3/2) ^ 2 * (x + 3/2) ^ 2 := by
  rw [detAt4, block_eq]
  simp [A, B, C, Matrix.det_succ_row_zero, Fin.sum_univ_succ, Matrix.one_apply]
  simp [Fin.succAbove, Fin.lt_def]
  ring

theorem charD (x : ℝ) :
    detAt (block A B D) x = (x ^ 2 + x - 7/4) * (x ^ 2 - x - 7/4) := by
  rw [detAt4, block_eq]
  simp [A, B, D, Matrix.det_succ_row_zero, Fin.sum_univ_succ, Matrix.one_apply]
  simp [Fin.succAbove, Fin.lt_def]
  ring

end PF6_283285

open PF6_283285 in
theorem OMA.solution : type_of% @OMA.S_mo_283285.main := by
  have h2 := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have h2p : 0 < Real.sqrt 2 := by positivity
  refine ⟨2, A, B, C, D, 3/2, (1 + 2 * Real.sqrt 2) / 2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_⟩
  · exact tt 0 1
  · exact tt (1/2) 0
  · exact tt 0 2
  · exact tt 0 (-2)
  · simp [A, Matrix.det_fin_two]
  all_goals try (unfold Commute SemiconjBy; ext i j; fin_cases i <;> fin_cases j <;>
    simp [A, B, C, D, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num)
  · intro x; simp [detAt, C, D, Matrix.det_fin_two, Matrix.one_apply]
  · refine ⟨by simp only [Set.mem_ofPred_eq, charC]; ring, fun x hx => ?_⟩
    simp only [Set.mem_ofPred_eq, charC] at hx
    rcases mul_eq_zero.1 hx with h | h
    · have := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h; linarith
    · have := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h; linarith
  · refine ⟨?_, fun x hx => ?_⟩
    · show detAt (block A B D) ((1 + 2 * Real.sqrt 2) / 2) = 0
      rw [charD]
      have e : ((1 + 2 * Real.sqrt 2) / 2) ^ 2 - (1 + 2 * Real.sqrt 2) / 2 - 7/4 = 0 := by
        linear_combination h2
      rw [e, mul_zero]
    simp only [Set.mem_ofPred_eq, charD] at hx
    rcases mul_eq_zero.1 hx with h | h
    · nlinarith [sq_nonneg (x - (1 + 2 * Real.sqrt 2) / 2), sq_nonneg (x + 1/2)]
    · nlinarith [sq_nonneg (x - (1 + 2 * Real.sqrt 2) / 2), sq_nonneg (x - 1/2)]
  intro h
  have : Real.sqrt 2 = 1 := by linarith
  rw [this] at h2; norm_num at h2
