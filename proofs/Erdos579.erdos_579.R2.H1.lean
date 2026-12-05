import OMAReductions.R_Erdos579_erdos_579_R2
import Mathlib

open Filter SimpleGraph
open scoped Classical

theorem OMA.solution : OMA.R_Erdos579_erdos_579_R2.H1 := by
  intro h2 δ hδ
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hδ
  obtain ⟨k, hk, h⟩ := h2 (m + 1) (Nat.succ_pos m)
  have hk' : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  refine ⟨1 / (k : ℝ), by positivity, ?_⟩
  filter_upwards [h] with n hn G hG hE
  have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have h1 : (n : ℝ) ^ 2 ≤ ((m : ℝ) + 1) * (G.edgeFinset.card : ℝ) := by
    have h0 : (n : ℝ) ^ 2 / ((m : ℝ) + 1) ≤ (G.edgeFinset.card : ℝ) := by
      calc (n : ℝ) ^ 2 / ((m : ℝ) + 1) = 1 / ((m : ℝ) + 1) * (n : ℝ) ^ 2 := by ring
        _ ≤ δ * (n : ℝ) ^ 2 := mul_le_mul_of_nonneg_right hm.le (sq_nonneg _)
        _ ≤ _ := hE
    rw [div_le_iff₀ hm1] at h0
    linarith
  have hn2 : n ^ 2 ≤ (m + 1) * G.edgeFinset.card := by exact_mod_cast h1
  have h3 : (n : ℝ) ≤ (k : ℝ) * (G.indepNum : ℝ) := by exact_mod_cast hn G hG hn2
  rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hk']
  linarith
