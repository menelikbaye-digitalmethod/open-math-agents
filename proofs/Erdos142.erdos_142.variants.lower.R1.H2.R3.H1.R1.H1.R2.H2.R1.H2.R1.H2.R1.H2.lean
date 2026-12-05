import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R2_H2_R1_H2_R1_H2_R1
import Mathlib

open Erdos142 Real

theorem OMA.solution :
    OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R2_H2_R1_H2_R1_H2_R1.H2 := by
  intro k b C c ε hb hε h m hm
  have hbm : 2 ≤ b ^ m := le_trans hb (Nat.le_self_pow (by omega) b)
  have hspec := h (b ^ m) hbm
  have hlog_nonneg : 0 ≤ log (b : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ b))
  have hm_nonneg : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  have hexp :
      -c * log ((b ^ m : ℕ) : ℝ) ^ ε = -(c * log (b : ℝ) ^ ε) * (m : ℝ) ^ ε := by
    rw [Nat.cast_pow, Real.log_pow, Real.mul_rpow hm_nonneg hlog_nonneg]
    ring
  rw [hexp] at hspec
  exact hspec
