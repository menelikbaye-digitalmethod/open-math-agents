import OMAReductions.R_Erdos457_erdos_457_variants_one_sub_R2
import Mathlib

open Filter Asymptotics

theorem OMA.solution : OMA.R_Erdos457_erdos_457_variants_one_sub_R2.H1 := by
  unfold OMA.R_Erdos457_erdos_457_variants_one_sub_R2.H1
  rintro ⟨m, hm⟩
  have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  refine ⟨1 / ((m : ℝ) + 1), by positivity, ?_⟩
  filter_upwards [hm] with n hn
  have e : (1 : ℝ) - 1 / ((m : ℝ) + 1) = (m : ℝ) / ((m : ℝ) + 1) := by
    first
      | (field_simp; ring)
      | field_simp
  rw [e, div_mul_eq_mul_div, lt_div_iff₀ hm1]
  linarith [hn, mul_comm ((m : ℝ) + 1) ((Erdos457.q n (Real.log n) : ℕ) : ℝ)]
