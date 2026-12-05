import OMAReductions.R_Erdos455_erdos_455_R2
import Mathlib

-- Step Erdos455.erdos_455.R2.H1: hypothesis H1 of reduction Erdos455.erdos_455.R2
-- Credit: @muhuuh
-- Given b, take a natural K > b; eventually K n² ≤ q(n), so q(n)/n² ≥ K ≥ b for n ≥ 1.

open Filter

theorem OMA.solution : OMA.R_Erdos455_erdos_455_R2.H1 := by
  intro hcore q hq hprop
  rw [tendsto_atTop]
  intro b
  obtain ⟨K, hK⟩ := exists_nat_gt b
  obtain ⟨N, hN⟩ := hcore q hq hprop K
  filter_upwards [eventually_ge_atTop (max N 1)] with n hn
  have hnN : N ≤ n := le_trans (le_max_left _ _) hn
  have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
  have hle := hN n hnN
  have hn2 : (0 : ℝ) < (n : ℝ) ^ 2 := by
    have : (0 : ℝ) < n := by exact_mod_cast hn1
    exact pow_pos this 2
  have hleR : (K : ℝ) * (n : ℝ) ^ 2 ≤ (q n : ℝ) := by exact_mod_cast hle
  rw [le_div_iff₀ hn2]
  nlinarith
