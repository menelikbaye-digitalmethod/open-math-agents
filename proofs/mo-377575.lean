import OMAStatements.S_mo_377575

namespace OMA.P377575

open Matrix

theorem key (A Q U : Matrix (Fin 2) (Fin 2) ℂ) (hAT : A.transpose = A)
    (hN : (A - Complex.I • 1) * (A - Complex.I • 1) = 0) (hQ : Q * Q.transpose = 1)
    (hU : ∀ i j, j < i → U i j = 0) (hA : A = Q * U * Q.transpose) :
    A - Complex.I • 1 = 0 := by
  have hQ' : Q.transpose * Q = 1 := mul_eq_one_comm.1 hQ
  have hU' : U = Q.transpose * A * Q := by
    rw [hA]
    calc U = (Q.transpose * Q) * U * (Q.transpose * Q) := by rw [hQ', one_mul, mul_one]
      _ = Q.transpose * (Q * U * Q.transpose) * Q := by simp only [Matrix.mul_assoc]
  have hUT : U.transpose = U := by
    rw [hU', Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hAT,
      Matrix.mul_assoc]
  have h10 : U 1 0 = 0 := hU 1 0 (by decide)
  have h01 : U 0 1 = 0 := by
    have := congrFun (congrFun hUT 1) 0
    rw [Matrix.transpose_apply] at this
    rw [this, h10]
  set N := A - Complex.I • 1 with hNdef
  have hM : Q.transpose * N * Q = U - Complex.I • 1 := by
    rw [hNdef, Matrix.mul_sub, Matrix.sub_mul, ← hU', Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_one, hQ']
  have hMM : (U - Complex.I • 1) * (U - Complex.I • 1) = 0 := by
    rw [← hM]
    calc Q.transpose * N * Q * (Q.transpose * N * Q)
        = Q.transpose * N * (Q * Q.transpose) * N * Q := by simp only [Matrix.mul_assoc]
      _ = 0 := by rw [hQ, Matrix.mul_one, Matrix.mul_assoc Q.transpose N N, hN]; simp
  have e00 := congrFun (congrFun hMM 0) 0
  have e11 := congrFun (congrFun hMM 1) 1
  simp [Matrix.mul_apply, Fin.sum_univ_two, h01, h10] at e00 e11
  have hM0 : U - Complex.I • 1 = 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [h01, h10, sub_eq_zero.1 e00, sub_eq_zero.1 e11]
  have : N = Q * (Q.transpose * N * Q) * Q.transpose := by
    calc N = (Q * Q.transpose) * N * (Q * Q.transpose) := by rw [hQ, one_mul, mul_one]
      _ = Q * (Q.transpose * N * Q) * Q.transpose := by simp only [Matrix.mul_assoc]
  rw [this, hM, hM0]
  simp

end OMA.P377575

open OMA.P377575 in
theorem OMA.solution : type_of% @OMA.S_mo_377575.main := by
  rintro ⟨Q, U, hQ, hU, hA⟩
  have hAT : (!![2 * Complex.I, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℂ).transpose =
      !![2 * Complex.I, 1; 1, 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  have hN : (!![2 * Complex.I, 1; 1, 0] - Complex.I • 1 : Matrix (Fin 2) (Fin 2) ℂ) *
      (!![2 * Complex.I, 1; 1, 0] - Complex.I • 1) = 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring_nf <;>
      simp [Complex.I_sq]
  have h := key _ Q U hAT hN hQ hU hA
  have := congrFun (congrFun h 0) 1
  simp at this
