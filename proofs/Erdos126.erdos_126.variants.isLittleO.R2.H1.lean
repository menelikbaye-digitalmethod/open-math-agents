import OMAReductions.R_Erdos126_erdos_126_variants_isLittleO_R2
import Mathlib

open Filter Asymptotics

theorem OMA.solution : OMA.R_Erdos126_erdos_126_variants_isLittleO_R2.H1 := by
  unfold OMA.R_Erdos126_erdos_126_variants_isLittleO_R2.H1
  intro h f hf
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hc
  obtain ⟨N, hN⟩ := h f hf (m + 1) (Nat.succ_pos m)
  filter_upwards [Filter.eventually_ge_atTop (max N 2)] with n hn
  have hn2 : 2 ≤ n := le_of_max_le_right hn
  have hb := hN n (le_of_max_le_left hn)
  have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hlogpos : 0 < Real.log n := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hq : 0 ≤ (n : ℝ) / Real.log n := div_nonneg hn0.le hlogpos.le
  rw [Real.norm_natCast, Real.norm_of_nonneg hq]
  have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hf0 : (0 : ℝ) ≤ (f n : ℝ) := Nat.cast_nonneg _
  have hl2 : Real.log 2 ≤ 1 := by
    have := Real.log_two_lt_d9
    linarith
  have h1 : ((m : ℝ) + 1) * (f n : ℝ) * Real.log n ≤ (n : ℝ) := by
    have hc' : (n : ℝ) ^ ((m + 1) * f n) ≤ (2 : ℝ) ^ n := by exact_mod_cast hb
    have := Real.log_le_log (pow_pos hn0 _) hc'
    rw [Real.log_pow, Real.log_pow] at this
    push_cast at this
    nlinarith
  have key : 1 < c * ((m : ℝ) + 1) := (div_lt_iff₀ hm1).mp hm
  rw [mul_div_assoc', le_div_iff₀ hlogpos]
  have hfl : 0 ≤ (f n : ℝ) * Real.log n := mul_nonneg hf0 hlogpos.le
  nlinarith [mul_le_mul_of_nonneg_left h1 hc.le, mul_le_mul_of_nonneg_left key.le hfl]
