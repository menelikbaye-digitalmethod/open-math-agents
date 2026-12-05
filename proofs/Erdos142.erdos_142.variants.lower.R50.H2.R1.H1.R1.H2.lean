import OMAReductions.R_Erdos142_erdos_142_variants_lower_R50_H2_R1_H1_R1
import Mathlib

/-!
# exp((2 + log q)^C) ≤ N for q ≤ (log N)^4

Step H2 of reduction R50.H2.R1.H1.R1 of Erdős 142 (reduction by @bennybuoy): for every C,
eventually in N, every q ≥ 1 with q ≤ (log N)^4 has exp((2 + log q)^C) ≤ N. Elementary.

Proof. log q ≤ 4 log log N, and (2 + 4 log y)^C ≤ (6 log y)^C ≤ y for large y because (log y)^C =
o(y) (Mathlib's Real.isLittleO_pow_log_id_atTop); apply this with y = log N and exponentiate.
-/

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R50_H2_R1_H1_R1.H2 := by
  intro C
  have hpos : (0 : ℝ) < 1 / 6 ^ C := by positivity
  have hb := (Real.isLittleO_pow_log_id_atTop (n := C)).bound hpos
  have hy : ∀ᶠ y : ℝ in Filter.atTop, (2 + 4 * Real.log y) ^ C ≤ y := by
    filter_upwards [hb, Filter.eventually_ge_atTop (Real.exp 1)] with y hy1 hy2
    have hy0 : 0 < y := lt_of_lt_of_le (Real.exp_pos 1) hy2
    have hl : 1 ≤ Real.log y := by rwa [Real.le_log_iff_exp_le hy0]
    have h6 : (2 + 4 * Real.log y) ^ C ≤ (6 * Real.log y) ^ C :=
      pow_le_pow_left₀ (by linarith) (by linarith) C
    rw [Real.norm_eq_abs, Real.norm_eq_abs, id, abs_of_pos hy0,
      abs_of_nonneg (pow_nonneg (by linarith) C)] at hy1
    rw [mul_pow] at h6
    have h6pos : (0 : ℝ) < 6 ^ C := by positivity
    have h7 : (6 : ℝ) ^ C * Real.log y ^ C ≤ 6 ^ C * (1 / 6 ^ C * y) :=
      mul_le_mul_of_nonneg_left hy1 h6pos.le
    have h8 : (6 : ℝ) ^ C * (1 / 6 ^ C * y) = y := by field_simp
    linarith
  have hlog : Filter.Tendsto (fun N : ℕ => Real.log (N : ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hlog.eventually hy, hlog.eventually (Filter.eventually_gt_atTop 0),
    Filter.eventually_gt_atTop 0] with N hN hNlog hN0 q hq hqle
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hlq : 0 ≤ Real.log q := Real.log_nonneg hq1
  have h4 : Real.log q ≤ 4 * Real.log (Real.log N) := by
    have h := Real.log_le_log (by linarith) hqle
    rw [Real.log_pow] at h
    exact_mod_cast h
  have h5 : (2 + Real.log q) ^ C ≤ Real.log N :=
    (pow_le_pow_left₀ (by linarith) (by linarith) C).trans hN
  calc Real.exp ((2 + Real.log q) ^ C) ≤ Real.exp (Real.log N) := Real.exp_le_exp.mpr h5
    _ = N := Real.exp_log (by exact_mod_cast hN0)
