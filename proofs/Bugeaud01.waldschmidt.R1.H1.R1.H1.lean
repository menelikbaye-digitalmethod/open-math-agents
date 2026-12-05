import OMAReductions.R_Bugeaud01_waldschmidt_R1_H1_R1
import Mathlib

/-!
# Bugeaud01.waldschmidt.R1.H1.R1.H1: an integer-power bound gives the real-exponent bound

Take c = k: for n ≥ max N 1, 1 < n^k d gives n^(-k) = 1 / n^k < d.
-/

open Filter

theorem OMA.solution : OMA.R_Bugeaud01_waldschmidt_R1_H1_R1.H1 := by
  rintro ⟨k, N, hk, h⟩
  refine ⟨k, by exact_mod_cast hk, ?_⟩
  filter_upwards [eventually_ge_atTop (max N 1)] with n hn
  have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
  have hpos : (0 : ℝ) < (n : ℝ) ^ k := by
    have : (0 : ℝ) < n := by exact_mod_cast hn1
    positivity
  have h1 := h n (le_trans (le_max_left _ _) hn)
  rw [Real.rpow_neg (Nat.cast_nonneg _), Real.rpow_natCast, inv_eq_one_div, div_lt_iff₀ hpos]
  linarith
