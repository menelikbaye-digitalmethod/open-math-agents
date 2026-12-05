import OMAReductions.R_oeis_a144104_R1
import Mathlib

open OMA.S_oeis_a144104

theorem OMA.solution : OMA.R_oeis_a144104_R1.H1 := by
  intro h n hn
  obtain ⟨h1, h2⟩ := h n hn
  refine ⟨?_, h2⟩
  have ha : (0 : ℝ) ≤ (prime (n + 1) : ℝ) := Nat.cast_nonneg _
  have hb : (0 : ℝ) ≤ (prime n : ℝ) := Nat.cast_nonneg _
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have key1 : ((prime (n + 1) : ℝ) ^ ((1 : ℝ) / ((n : ℝ) + 1))) ^ (n * (n + 1)) =
      (prime (n + 1) : ℝ) ^ n := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul ha, ← Real.rpow_natCast]
    congr 1
    push_cast
    field_simp
  have key2 : ((prime n : ℝ) ^ ((1 : ℝ) / (n : ℝ))) ^ (n * (n + 1)) =
      (prime n : ℝ) ^ (n + 1) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hb, ← Real.rpow_natCast]
    congr 1
    push_cast
    field_simp
  have hlt : ((prime (n + 1) : ℕ) : ℝ) ^ n < ((prime n : ℕ) : ℝ) ^ (n + 1) := by
    exact_mod_cast h1
  apply lt_of_pow_lt_pow_left₀ (n * (n + 1)) (Real.rpow_nonneg hb _)
  rw [key1, key2]
  exact hlt
