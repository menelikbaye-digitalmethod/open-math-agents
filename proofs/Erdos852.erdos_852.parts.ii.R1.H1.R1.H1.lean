import OMAReductions.R_Erdos852_erdos_852_parts_ii_R1_H1_R1
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-! Convert the dyadic run estimate to a bound in terms of the real cutoff. -/

open Filter Real

lemma OMA.erdos852_logb_two_bounds {y : ℝ} (hy : 1 ≤ y) :
    log y ≤ logb 2 y ∧ logb 2 y ≤ 2 * log y := by
  have hpos : 0 < log 2 := log_pos (by norm_num)
  have hlo := one_sub_inv_le_log_of_pos (show 0 < (2 : ℝ) by norm_num)
  have hhi := log_le_sub_one_of_pos (show 0 < (2 : ℝ) by norm_num)
  have hlog := log_nonneg hy
  constructor
  · apply (le_div_iff₀ hpos).2
    have h : log 2 ≤ 1 := by linarith
    simpa using mul_le_mul_of_nonneg_left h hlog
  · apply (div_le_iff₀ hpos).2
    have h : 0 ≤ 2 * log 2 - 1 := by linarith
    nlinarith only [mul_nonneg hlog h]

theorem OMA.solution : OMA.R_Erdos852_erdos_852_parts_ii_R1_H1_R1.H1 := by
  rintro ⟨C, K, hC, hrun⟩
  have hCpos : 0 < (C : ℝ) := by exact_mod_cast hC
  refine ⟨6 * (C : ℝ), by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    tendsto_log_atTop.eventually_ge_atTop (max (K : ℝ) 1),
    (tendsto_log_atTop.comp tendsto_log_atTop).eventually_ge_atTop 2] with x hx hlog hloglog
  change 2 ≤ log (log x) at hloglog
  have hlog_one : 1 ≤ log x := (le_max_right _ _).trans hlog
  obtain ⟨hbase_lo, hbase_hi⟩ := OMA.erdos852_logb_two_bounds hx
  let k := ⌊logb 2 x⌋₊ + 1
  have hbase_lt : logb 2 x < (k : ℝ) := Nat.lt_succ_floor _
  have hlog_lt : log x < (k : ℝ) := hbase_lo.trans_lt hbase_lt
  have hKreal : (K : ℝ) ≤ k := (le_max_left _ _).trans (hlog.trans hlog_lt.le)
  have hK : K ≤ k := by exact_mod_cast hKreal
  have hk_upper : (k : ℝ) ≤ 3 * log x := by
    have hf := Nat.floor_le ((log_nonneg hx).trans hbase_lo)
    simp only [k, Nat.cast_add, Nat.cast_one]
    linarith
  have hxpow : x < (2 : ℝ) ^ k := by
    rw [← rpow_natCast]
    exact (logb_lt_iff_lt_rpow (by norm_num) (zero_lt_one.trans_le hx)).mp hbase_lt
  have hk_logb : log (log x) ≤ logb 2 k :=
    (log_le_log (zero_lt_one.trans_le hlog_one) hlog_lt.le).trans
      (OMA.erdos852_logb_two_bounds (hlog_one.trans hlog_lt.le)).1
  have hf := Nat.lt_floor_add_one (logb (2 : ℕ) (k : ℝ))
  rw [natFloor_logb_natCast] at hf
  have hk_lower : log (log x) ≤ 2 * (Nat.log 2 k : ℝ) := by
    push_cast at hf
    linarith only [hk_logb, hf, hloglog]
  intro n hn H hH
  have hn' : n < 2 ^ k := by exact_mod_cast hn.trans hxpow
  have hdiscrete : (H : ℝ) * (Nat.log 2 k : ℝ) ≤ (C : ℝ) * k := by
    exact_mod_cast hrun k hK n hn' H hH
  apply (le_div_iff₀ (by linarith only [hloglog] : 0 < log (log x))).2
  calc
    (H : ℝ) * log (log x) ≤ H * (2 * (Nat.log 2 k : ℝ)) :=
      mul_le_mul_of_nonneg_left hk_lower (Nat.cast_nonneg H)
    _ = 2 * ((H : ℝ) * (Nat.log 2 k : ℝ)) := by ring
    _ ≤ 2 * ((C : ℝ) * k) := by gcongr
    _ ≤ 2 * ((C : ℝ) * (3 * log x)) := by gcongr
    _ = 6 * (C : ℝ) * log x := by ring
