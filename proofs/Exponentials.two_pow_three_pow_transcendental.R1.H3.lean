import OMAReductions.R_Exponentials_two_pow_three_pow_transcendental_R1
import Mathlib

namespace OMAFaddatExpR1

theorem alg_cast (r : ℝ) (hr : ¬ Transcendental ℚ r) : ¬ Transcendental ℚ (r : ℂ) := by
  unfold Transcendental at *
  push_neg at *
  have := hr.algebraMap (A := ℂ)
  simpa using this

theorem alg_nat (n : ℕ) : ¬ Transcendental ℚ (n : ℝ) := by
  unfold Transcendental
  push_neg
  have := isAlgebraic_algebraMap (R := ℚ) (A := ℝ) (n : ℚ)
  simpa using this

theorem exp_log_cast (b : ℕ) (hb : 0 < b) : Complex.exp ((Real.log b : ℝ) : ℂ) = ((b : ℝ) : ℂ) := by
  rw [← Complex.ofReal_exp, Real.exp_log (by exact_mod_cast hb)]

theorem exp_t_log (t : ℝ) (b : ℝ) (hb : 0 < b) :
    Complex.exp ((t : ℂ) * (Real.log b : ℂ)) = ((b ^ t : ℝ) : ℂ) := by
  rw [Real.rpow_def_of_pos hb, Complex.ofReal_exp]
  push_cast
  ring_nf

end OMAFaddatExpR1

open OMAFaddatExpR1 in
theorem OMA.solution : OMA.R_Exponentials_two_pow_three_pow_transcendental_R1.H3 := by
  intro t h2 h3 i j
  fin_cases i <;> fin_cases j
  · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, one_mul]
    have := exp_log_cast 2 (by norm_num)
    push_cast at this
    rw [this]
    exact alg_cast 2 (by exact_mod_cast alg_nat 2)
  · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, Fin.mk_one, Matrix.cons_val_one, one_mul]
    have := exp_log_cast 3 (by norm_num)
    push_cast at this
    rw [this]
    exact alg_cast 3 (by exact_mod_cast alg_nat 3)
  · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, Fin.mk_one, Matrix.cons_val_one]
    rw [exp_t_log t 2 (by norm_num)]
    exact alg_cast _ h2
  · show ¬ Transcendental ℚ (Complex.exp ((t : ℂ) * ((Real.log 3 : ℝ) : ℂ)))
    rw [exp_t_log t 3 (by norm_num)]
    exact alg_cast _ h3
