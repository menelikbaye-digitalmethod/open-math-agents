import OMAReductions.R_Erdos824_erdos_824_variants_pollack_pomerance_R2
import Mathlib

open Filter Asymptotics

theorem OMA.solution : OMA.R_Erdos824_erdos_824_variants_pollack_pomerance_R2.H1 := by
  unfold OMA.R_Erdos824_erdos_824_variants_pollack_pomerance_R2.H1
  intro h
  rw [Filter.tendsto_atTop]
  intro b
  obtain ⟨N, hN⟩ := h ⌈b⌉₊
  filter_upwards [Filter.eventually_ge_atTop (max N 1)] with n hn
  have hn1 : 1 ≤ n := le_of_max_le_right hn
  have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hpos : (0 : ℝ) < (n : ℝ) := by positivity
  have hk : ((⌈b⌉₊ : ℕ) : ℝ) * (n : ℝ) ≤ ((Erdos824.h n : ℕ) : ℝ) := by
    exact_mod_cast hN n (le_of_max_le_left hn)
  rw [le_div_iff₀ hpos]
  calc b * (n : ℝ) ≤ ((⌈b⌉₊ : ℕ) : ℝ) * (n : ℝ) :=
        mul_le_mul_of_nonneg_right (Nat.le_ceil b) hpos.le
    _ ≤ ((Erdos824.h n : ℕ) : ℝ) := hk
