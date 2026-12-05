import OMAReductions.R_Erdos142_erdos_142_variants_lower_R4_H1_R13_H3_R3_H2_R1
import Mathlib
-- Step Erdos142.erdos_142.variants.lower.R4.H1.R13.H3.R3.H2.R1.H1: hypothesis H1 of reduction Erdos142.erdos_142.variants.lower.R4.H1.R13.H3.R3.H2.R1
-- Credit: @weed1231

open Filter

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R4_H1_R13_H3_R3_H2_R1.H1 := by
  intro f ε C hε hf hev
  have hq0 : (0 : ℝ) ≤ (2 : ℝ) ^ (-ε) := by positivity
  have hq1 : (2 : ℝ) ^ (-ε) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hs : Summable (fun m : ℕ => C * ((2 : ℝ) ^ (-ε)) ^ m) :=
    (summable_geometric_of_lt_one hq0 hq1).mul_left C
  refine Summable.of_norm_bounded_eventually_nat hs ?_
  filter_upwards [hev] with m hm
  have hA : 0 < (2 : ℝ) ^ ((1 + ε) * (m : ℝ)) := by positivity
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hA.le (hf m))]
  have e : (2 : ℝ) ^ ((1 + ε) * (m : ℝ)) * (2 : ℝ) ^ (-((1 + 2 * ε) * (m : ℝ))) =
      ((2 : ℝ) ^ (-ε)) ^ m := by
    rw [← Real.rpow_add (by norm_num), ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    ring_nf
  calc (2 : ℝ) ^ ((1 + ε) * (m : ℝ)) * f m
        ≤ (2 : ℝ) ^ ((1 + ε) * (m : ℝ)) * (C * (2 : ℝ) ^ (-((1 + 2 * ε) * (m : ℝ)))) :=
        mul_le_mul_of_nonneg_left hm hA.le
    _ = C * ((2 : ℝ) ^ ((1 + ε) * (m : ℝ)) * (2 : ℝ) ^ (-((1 + 2 * ε) * (m : ℝ)))) := by ring
    _ = C * ((2 : ℝ) ^ (-ε)) ^ m := by rw [e]
