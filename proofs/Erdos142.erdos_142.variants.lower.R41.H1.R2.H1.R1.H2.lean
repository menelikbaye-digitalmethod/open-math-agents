import OMAReductions.R_Erdos142_erdos_142_variants_lower_R41_H1_R2_H1_R1
import Mathlib

/-!
# Iterated Logarithm Polynomial Growth Bound (`Erdos142...R41.H1.R2.H1.R1.H2`)

For any `C > 0` and `k : ℕ`, let `y = log N` and `w = log y = log (log N)`. Once `y ≥ 3` and
`w ≥ max 1 (C * 6 ^ k * (k + 1) ^ (k + 1))`:
1. Every `q : ℕ` with `(q : ℝ) ≤ y ^ 4` satisfies `0 ≤ 2 + log q ≤ 6 * w` (handling `q = 0` via
   `log 0 = 0` and `q ≥ 1` via `log q ≤ log (y ^ 4) = 4 * w`).
2. From `w / (k + 1) ≤ exp (w / (k + 1))` raised to power `k + 1`, we obtain
   `w ^ (k + 1) ≤ (k + 1) ^ (k + 1) * y`, hence `C * (6 * w) ^ k ≤ y`.
-/

namespace Erdos142R41IteratedLog

lemma exp_pow_nat (x : ℝ) (n : ℕ) : (Real.exp x) ^ n = Real.exp ((n : ℝ) * x) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ih, ← Real.exp_add]
    congr 1
    push_cast
    ring

end Erdos142R41IteratedLog

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R41_H1_R2_H1_R1.H2 := by
  intro C hC k
  let B : ℝ := max 1 (C * (6 : ℝ) ^ k * ((k : ℝ) + 1) ^ (k + 1))
  have hlog1 : Filter.Tendsto (fun N : ℕ => Real.log (N : ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hlog2 : Filter.Tendsto (fun N : ℕ => Real.log (Real.log (N : ℝ))) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp hlog1
  filter_upwards [hlog1.eventually (Filter.eventually_ge_atTop (3 : ℝ)),
    hlog2.eventually (Filter.eventually_ge_atTop B)] with N hy3 hwB
  change 3 ≤ Real.log (N : ℝ) at hy3
  change B ≤ Real.log (Real.log (N : ℝ)) at hwB
  set y : ℝ := Real.log (N : ℝ)
  set w : ℝ := Real.log y
  have hy_pos : 0 < y := by linarith
  have hw_ge1 : 1 ≤ w := (le_max_left 1 _).trans hwB
  have hw_pos : 0 < w := by linarith
  have hw_big : C * (6 : ℝ) ^ k * ((k : ℝ) + 1) ^ (k + 1) ≤ w := (le_max_right 1 _).trans hwB
  have hexp_w : Real.exp w = y := Real.exp_log hy_pos
  intro q hq
  have hq_nonneg : 0 ≤ 2 + Real.log (q : ℝ) := by
    rcases eq_or_ne q 0 with rfl | hq0
    · simp
    · have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hq0
      linarith [Real.log_nonneg hq1]
  have hq_upper : 2 + Real.log (q : ℝ) ≤ 6 * w := by
    rcases eq_or_ne q 0 with rfl | hq0
    · simp only [Nat.cast_zero, Real.log_zero, add_zero]
      linarith
    · have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hq0
      have hlog_q : Real.log (q : ℝ) ≤ 4 * w := by
        calc Real.log (q : ℝ)
            ≤ Real.log (y ^ 4) := Real.log_le_log hq_pos hq
          _ = 4 * w := by rw [Real.log_pow]; ring
      linarith
  have hpow_le : (2 + Real.log (q : ℝ)) ^ k ≤ (6 * w) ^ k :=
    pow_le_pow_left₀ hq_nonneg hq_upper k
  have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hstep : w / ((k : ℝ) + 1) ≤ Real.exp (w / ((k : ℝ) + 1)) := by
    linarith [Real.add_one_le_exp (w / ((k : ℝ) + 1))]
  have hpow_exp : (w / ((k : ℝ) + 1)) ^ (k + 1) ≤ y := by
    calc (w / ((k : ℝ) + 1)) ^ (k + 1)
        ≤ (Real.exp (w / ((k : ℝ) + 1))) ^ (k + 1) :=
          pow_le_pow_left₀ (by positivity) hstep (k + 1)
      _ = Real.exp ((((k + 1 : ℕ) : ℝ)) * (w / ((k : ℝ) + 1))) :=
          Erdos142R41IteratedLog.exp_pow_nat _ _
      _ = Real.exp w := by
          congr 1
          push_cast
          field_simp [hk1_pos.ne']
      _ = y := hexp_w
  have hw_pow : w ^ (k + 1) ≤ ((k : ℝ) + 1) ^ (k + 1) * y := by
    have hdiv_pow : (w / ((k : ℝ) + 1)) ^ (k + 1) = w ^ (k + 1) / ((k : ℝ) + 1) ^ (k + 1) :=
      div_pow w ((k : ℝ) + 1) (k + 1)
    rw [hdiv_pow, div_le_iff₀ (pow_pos hk1_pos (k + 1))] at hpow_exp
    linarith
  have hmain_w : w * (C * (6 * w) ^ k) ≤ w * y := by
    calc w * (C * (6 * w) ^ k)
        = (C * (6 : ℝ) ^ k) * w ^ (k + 1) := by rw [mul_pow]; ring
      _ ≤ (C * (6 : ℝ) ^ k) * (((k : ℝ) + 1) ^ (k + 1) * y) :=
          mul_le_mul_of_nonneg_left hw_pow (by positivity)
      _ = (C * (6 : ℝ) ^ k * ((k : ℝ) + 1) ^ (k + 1)) * y := by ring
      _ ≤ w * y := mul_le_mul_of_nonneg_right hw_big hy_pos.le
  have h6w_le_y : C * (6 * w) ^ k ≤ y := le_of_mul_le_mul_left hmain_w hw_pos
  exact (mul_le_mul_of_nonneg_left hpow_le hC.le).trans h6w_le_y
