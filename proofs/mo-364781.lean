import OMAStatements.S_mo_364781

open OMA.S_mo_364781 Matrix

def A : Matrix (Fin 3) (Fin 3) ℝ := !![0, 1, 0; -1, 0, 0; 0, 0, 0]
def B : Matrix (Fin 3) (Fin 3) ℝ := !![0, -1, 0; 1, 0, 1; 0, 0, 0]
def X : Matrix (Fin 3) (Fin 3) ℂ := !![0, 1, 0; -1, 0, 0; 0, 0, Complex.I]
def Y : Matrix (Fin 3) (Fin 3) ℂ := !![0, 1, Complex.I; -1, 0, -1; 0, 0, -Complex.I]

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_364781.main) := by
  intro H
  obtain ⟨P, Q, hP, hQ, h1, h2, h3⟩ := H 3 A B (by
    refine ⟨X, Y, fun c h => by simpa [X] using congrFun (congrFun h 0) 1,
      fun c h => by simpa [Y] using congrFun (congrFun h 0) 1, ?_, ?_, ?_⟩ <;>
      (ext i j; fin_cases i <;> fin_cases j <;> simp [A, B, X, Y, mul_apply, Fin.sum_univ_three]))
  have e1 (i j) := congrFun (congrFun h1 i) j
  have e2 (i j) := congrFun (congrFun h2 i) j
  have e3 (i j) := congrFun (congrFun h3 i) j
  have a00 := e1 0 0; have a01 := e1 0 1; have a02 := e1 0 2
  have a12 := e1 1 2; have a20 := e1 2 0; have a21 := e1 2 1
  have b00 := e3 0 0; have b01 := e3 0 1; have b02 := e3 0 2
  have b10 := e3 1 0; have b12 := e3 1 2; have b20 := e3 2 0; have b21 := e3 2 1
  have c02 := e2 0 2; have c12 := e2 1 2
  simp [A, B, mul_apply, Fin.sum_univ_three] at a00 a01 a02 a12 a20 a21 b00 b01 b02 b10 b12 b20 b21 c02 c12
  have hprod : ((P 0 0 - P 2 2) ^ 2 + P 0 1 ^ 2) * (Q 0 1 ^ 2 + Q 0 2 ^ 2) = 0 := by
    have : Q 1 2 = -Q 0 1 := by linarith
    have k1 : (P 0 0 - P 2 2) * Q 0 2 - P 0 1 * Q 0 1 = 0 := by
      rw [a12, a02, this] at c02; linarith
    have k2 : P 0 1 * Q 0 2 + (P 0 0 - P 2 2) * Q 0 1 = 0 := by
      rw [a00, a01, a02, a12, this] at c12; linarith
    linear_combination ((P 0 0 - P 2 2) * Q 0 2 - P 0 1 * Q 0 1) * k1 +
      (P 0 1 * Q 0 2 + (P 0 0 - P 2 2) * Q 0 1) * k2
  clear h1 h2 h3 e1 e2 e3 c02 c12
  rcases mul_eq_zero.mp hprod with hp0 | hq0
  · have hp1 : P 0 1 = 0 := by nlinarith [sq_nonneg (P 0 0 - P 2 2), sq_nonneg (P 0 1)]
    have hp2 : P 0 0 = P 2 2 := by nlinarith [sq_nonneg (P 0 0 - P 2 2), sq_nonneg (P 0 1)]
    refine hP (P 0 0) ?_
    ext i j; fin_cases i <;> fin_cases j <;> simp <;> linarith
  · have hq1 : Q 0 1 = 0 := by nlinarith [sq_nonneg (Q 0 1), sq_nonneg (Q 0 2)]
    have hq2 : Q 0 2 = 0 := by nlinarith [sq_nonneg (Q 0 1), sq_nonneg (Q 0 2)]
    refine hQ (Q 0 0) ?_
    ext i j; fin_cases i <;> fin_cases j <;> simp <;> linarith
