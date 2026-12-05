import OMAReductions.R_Mathoverflow17560_mathoverflow_17560_R1_H2_R1
import Mathlib

/-! If `2 ^ x` and `3 ^ x` are natural numbers, the four exponentials `exp (x_i * y_j)` are
`2`, `3`, `2 ^ x` and `3 ^ x`, all natural numbers, hence algebraic. -/

namespace OMA.Step_Mathoverflow17560_H2_R1_H3

theorem notT (z : ℂ) (m : ℕ) (h : z = m) : ¬ Transcendental ℚ z := by
  intro ht
  exact ht (h ▸ isAlgebraic_nat m)

theorem key (x b : ℝ) (m : ℕ) (hb : 0 < b) (h : b ^ x = m) :
    Complex.exp ((x : ℂ) * (Real.log b : ℂ)) = (m : ℂ) := by
  rw [← Complex.ofReal_mul, ← Complex.ofReal_exp, mul_comm, ← Real.rpow_def_of_pos hb, h]
  simp

theorem key1 (b : ℝ) (m : ℕ) (hb : 0 < b) (h : b = m) :
    Complex.exp ((1 : ℂ) * (Real.log b : ℂ)) = (m : ℂ) := by
  rw [one_mul, ← Complex.ofReal_exp, Real.exp_log hb, h]
  simp

end OMA.Step_Mathoverflow17560_H2_R1_H3

open OMA.Step_Mathoverflow17560_H2_R1_H3 in
theorem OMA.solution : OMA.R_Mathoverflow17560_mathoverflow_17560_R1_H2_R1.H3 := by
  intro x ⟨m2, h2⟩ ⟨m3, h3⟩ i j
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons]
  · exact notT _ 2 (key1 2 2 (by norm_num) (by norm_num))
  · exact notT _ 3 (key1 3 3 (by norm_num) (by norm_num))
  · exact notT _ m2 (key x 2 m2 (by norm_num) h2)
  · exact notT _ m3 (key x 3 m3 (by norm_num) h3)
