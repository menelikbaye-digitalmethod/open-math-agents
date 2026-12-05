import OMAReductions.R_Erdos142_erdos_142_variants_lower_R60_H2_R2_H2_R1
import Mathlib

/-!
# C (1 + log((log N)^4 + 1))^C ≤ log N for large N

Step H3 of reduction R60.H2.R2.H2.R1 of Erdős 142 (reduction by @bennybuoy): for every C,
eventually in N, C (1 + log((log N)^4 + 1))^C ≤ log N. Elementary.

Proof. with y = log N ≥ e we have log(y^4 + 1) ≤ log(2 y^4) ≤ 1 + 4 log y, so the left side is at
most C (6 log y)^C, and (log y)^C = o(y) (Mathlib's Real.isLittleO_pow_log_id_atTop) gives C 6^C
(log y)^C ≤ y for large y.
-/

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R60_H2_R2_H2_R1.H3 := by
  intro C
  have hK : (0 : ℝ) < (C : ℝ) * 6 ^ C + 1 := by positivity
  have hb := (Real.isLittleO_pow_log_id_atTop (n := C)).bound
    (show (0 : ℝ) < 1 / ((C : ℝ) * 6 ^ C + 1) by positivity)
  have hy : ∀ᶠ y : ℝ in Filter.atTop, (C : ℝ) * (1 + Real.log (y ^ 4 + 1)) ^ C ≤ y := by
    filter_upwards [hb, Filter.eventually_ge_atTop (Real.exp 1)] with y hy1 hy2
    have hy0 : 0 < y := lt_of_lt_of_le (Real.exp_pos 1) hy2
    have hl : 1 ≤ Real.log y := by rwa [Real.le_log_iff_exp_le hy0]
    have hy1' : 1 ≤ y := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have hy4 : 1 ≤ y ^ 4 := one_le_pow₀ hy1'
    have h4 : Real.log (y ^ 4 + 1) ≤ 1 + 4 * Real.log y := by
      have h6 : Real.log (y ^ 4 + 1) ≤ Real.log (2 * y ^ 4) :=
        Real.log_le_log (by positivity) (by linarith)
      rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow] at h6
      have hl2 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
      push_cast at h6
      linarith
    have h0 : 0 ≤ Real.log (y ^ 4 + 1) := Real.log_nonneg (by linarith)
    have h6 : (1 + Real.log (y ^ 4 + 1)) ^ C ≤ (6 * Real.log y) ^ C :=
      pow_le_pow_left₀ (by linarith) (by linarith) C
    rw [Real.norm_eq_abs, Real.norm_eq_abs, id, abs_of_pos hy0,
      abs_of_nonneg (pow_nonneg (by linarith) C)] at hy1
    rw [mul_pow] at h6
    have h7 : (C : ℝ) * ((6 : ℝ) ^ C * Real.log y ^ C)
        ≤ (C : ℝ) * ((6 : ℝ) ^ C * (1 / ((C : ℝ) * 6 ^ C + 1) * y)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hy1 (by positivity)) (by positivity)
    have h9 : (C : ℝ) * 6 ^ C * (1 / ((C : ℝ) * 6 ^ C + 1)) ≤ 1 := by
      rw [mul_one_div, div_le_one hK]
      linarith
    calc (C : ℝ) * (1 + Real.log (y ^ 4 + 1)) ^ C
        ≤ (C : ℝ) * ((6 : ℝ) ^ C * Real.log y ^ C) :=
          mul_le_mul_of_nonneg_left h6 (Nat.cast_nonneg C)
      _ ≤ (C : ℝ) * ((6 : ℝ) ^ C * (1 / ((C : ℝ) * 6 ^ C + 1) * y)) := h7
      _ = ((C : ℝ) * 6 ^ C * (1 / ((C : ℝ) * 6 ^ C + 1))) * y := by ring
      _ ≤ 1 * y := mul_le_mul_of_nonneg_right h9 hy0.le
      _ = y := one_mul y
  have hlog : Filter.Tendsto (fun N : ℕ => Real.log (N : ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hlog.eventually hy] with N hN
  exact hN
