import OMAReductions.R_Erdos853_erdos_853_parts_ii_R2
import Mathlib

open Filter Asymptotics

theorem OMA.solution : OMA.R_Erdos853_erdos_853_parts_ii_R2.H1 := by
  unfold OMA.R_Erdos853_erdos_853_parts_ii_R2.H1
  intro h
  rw [Filter.tendsto_atTop]
  intro b
  obtain ⟨N, hN⟩ := h ⌈b⌉₊
  filter_upwards [Filter.eventually_ge_atTop (max N 2)] with n hn
  have hnN : N ≤ n := le_of_max_le_left hn
  have hn2 : 2 ≤ n := le_of_max_le_right hn
  have hpow := hN n hnN
  have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hlogpos : 0 < Real.log n := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have h1 : (⌈b⌉₊ : ℝ) * Real.log n ≤ (Erdos853.r n : ℝ) * Real.log 2 := by
    have hc : ((n : ℝ) ^ ⌈b⌉₊) ≤ (2 : ℝ) ^ (Erdos853.r n) := by exact_mod_cast hpow
    have := Real.log_le_log (pow_pos hn0 _) hc
    rwa [Real.log_pow, Real.log_pow] at this
  have hl2 : Real.log 2 ≤ 1 := by
    have := Real.log_two_lt_d9
    linarith
  have hr0 : (0 : ℝ) ≤ Erdos853.r n := Nat.cast_nonneg _
  rw [le_div_iff₀ hlogpos]
  calc b * Real.log n ≤ (⌈b⌉₊ : ℝ) * Real.log n :=
        mul_le_mul_of_nonneg_right (Nat.le_ceil b) hlogpos.le
    _ ≤ (Erdos853.r n : ℝ) * Real.log 2 := h1
    _ ≤ (Erdos853.r n : ℝ) * 1 := mul_le_mul_of_nonneg_left hl2 hr0
    _ = (Erdos853.r n : ℝ) := mul_one _
