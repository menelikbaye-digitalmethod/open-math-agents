import OMAStatements.S_mo_288399
import Mathlib

-- Problem: gap between least eigenvalues of a correlation matrix and its submatrices
-- Take n = 3, A = 3/2 I - 1/2 J (diagonal 1, off-diagonal -1/2): psd with least value 0,
-- every deletion has least value 1/2, so 2*(1/2) = 1 > sqrt(1/2).

open OMA.S_mo_288399 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_288399.main) := by
  intro h
  let A : Matrix (Fin 3) (Fin 3) ℝ := !![1, -1/2, -1/2; -1/2, 1, -1/2; -1/2, -1/2, 1]
  have q (x : Fin 3 → ℝ) : quad A x = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 - x 0 * x 1 - x 0 * x 2
      - x 1 * x 2 := by
    simp [quad, Fin.sum_univ_three, A]; ring
  have nq (x : Fin 3 → ℝ) : normSq x = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
    simp [normSq, Fin.sum_univ_three]
  have p (x : Fin 3 → ℝ) : 0 ≤ quad A x := by
    rw [q]; nlinarith [sq_nonneg (x 0 - x 1), sq_nonneg (x 0 - x 2), sq_nonneg (x 1 - x 2)]
  have hd (i : Fin 3) : LeastOn A (fun x => x i = 0) (1 / 2) := by
    refine ⟨fun x hx => ?_, fun k => if k = i then 0 else 1, by simp, ?_, ?_⟩
    · rw [q, nq]
      fin_cases i <;> simp at hx <;> rw [hx] <;>
        nlinarith [sq_nonneg (x 0 - x 1), sq_nonneg (x 0 - x 2), sq_nonneg (x 1 - x 2)]
    all_goals fin_cases i <;> simp [q, nq] <;> norm_num
  obtain ⟨i, hi⟩ := h 3 (by norm_num) A (by ext i j; fin_cases i <;> fin_cases j <;> simp [A])
    (fun i => by fin_cases i <;> simp [A]) p 0 (fun _ => 1 / 2)
    ⟨fun x _ => by rw [q, nq]; nlinarith [p x, q x], fun _ => 1, trivial, by simp [nq]; norm_num,
      by simp [q, nq]⟩ hd 0
  simp [Fin.sum_univ_three, A] at hi
  norm_num at hi
  have h3 : √2 * (√2)⁻¹ = 1 := mul_inv_cancel₀ (by positivity)
  nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2,
    mul_le_mul_of_nonneg_left hi (Real.sqrt_nonneg 2)]
