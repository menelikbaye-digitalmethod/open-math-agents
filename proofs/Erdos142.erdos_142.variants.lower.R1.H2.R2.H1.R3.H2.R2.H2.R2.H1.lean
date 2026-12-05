import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R2_H1_R3_H2_R2_H2_R2

import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

open scoped Topology
open Filter Real

theorem m1_poly_exp_eventual (C c e : ℝ) (hc : 0 < c) (he : 0 < e) (m : ℕ) :
    ∀ᶠ x : ℝ in atTop, x ^ m * (C * exp (-c * x ^ e)) < 1 := by
  have ht := ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero
    ((m : ℝ) / e) c hc).comp (tendsto_rpow_atTop he)).mul_const C
  have hzero : Tendsto (fun x : ℝ => x ^ m * (C * exp (-c * x ^ e)))
      atTop (𝓝 0) := by
    have ht' : Tendsto (fun x : ℝ =>
        (x ^ e) ^ ((m : ℝ) / e) * exp (-c * x ^ e) * C) atTop (𝓝 0) := by
      simpa only [Function.comp_def, zero_mul] using ht
    apply ht'.congr'
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
    rw [← Real.rpow_mul hx,
      show e * ((m : ℝ) / e) = (m : ℝ) by field_simp [ne_of_gt he],
      Real.rpow_natCast]
    ring
  exact (tendsto_order.1 hzero).2 1 (by norm_num)

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R2_H1_R3_H2_R2_H2_R2.H1 := by
  intro C c ε hc hε
  have ht : Tendsto (fun N : ℕ => log (N : ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hg := ht.eventually (m1_poly_exp_eventual C (c / 2) ε (by positivity) hε 0)
  filter_upwards [hg] with N hN
  simp only [pow_zero, one_mul] at hN
  have heq : exp (-c * log (N : ℝ) ^ ε) =
      exp (-(c / 2) * log (N : ℝ) ^ ε) * exp (-(c / 2) * log (N : ℝ) ^ ε) := by
    rw [← exp_add]
    congr 1
    ring
  calc
    C * (N : ℝ) * exp (-c * log (N : ℝ) ^ ε) =
        (C * exp (-(c / 2) * log (N : ℝ) ^ ε)) *
          ((N : ℝ) * exp (-(c / 2) * log (N : ℝ) ^ ε)) := by rw [heq]; ring
    _ ≤ 1 * ((N : ℝ) * exp (-(c / 2) * log (N : ℝ) ^ ε)) :=
      mul_le_mul_of_nonneg_right hN.le (by positivity)
    _ = (N : ℝ) * exp (-(c / 2) * log (N : ℝ) ^ ε) := by ring
