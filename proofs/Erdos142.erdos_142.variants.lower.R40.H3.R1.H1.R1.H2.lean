import OMAReductions.R_Erdos142_erdos_142_variants_lower_R40_H3_R1_H1_R1
import Mathlib
open Real Filter

/-!
# Summability of exp(-c (log log 2^(j+2))^(1+η))

Step H2 of reduction R40.H3.R1.H1.R1 of Erdős 142 (reduction by @bennybuoy): for c, η > 0 the
series Σ_j exp(-c (log log 2^(j+2))^(1+η)) converges. Elementary calculus.

Proof. log 2^(j+2) = (j + 2) log 2 ≥ j / 2, so L = log log 2^(j+2) ≥ (log j) / 2 for j ≥ 4.
Once c L^η ≥ 4 we get c L^(1+η) ≥ 4 L ≥ 2 log j, so the term is at most j^(-2), which is
summable.
-/

namespace OMASummTwo142

/-- exp(-c (log log 2^(j+2))^(1+η)) is summable: for large j it is at most j^(-2). -/
theorem summ2 (c η : ℝ) (hc : 0 < c) (hη : 0 < η) :
    Summable (fun j : ℕ =>
      exp (-c * log (log ((2 : ℝ) ^ (j + 2))) ^ (1 + η))) := by
  have hs : Summable (fun j : ℕ => (j : ℝ) ^ (-2 : ℝ)) :=
    summable_nat_rpow.mpr (by norm_num)
  have hlogm : Filter.Tendsto (fun m : ℕ => log (m : ℝ) / 2) atTop atTop :=
    (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).atTop_div_const (by norm_num)
  have hev : ∀ᶠ m : ℕ in atTop, 4 / c ≤ (log (m : ℝ) / 2) ^ η :=
    ((tendsto_rpow_atTop hη).comp hlogm).eventually_ge_atTop _
  apply Summable.of_norm_bounded_eventually_nat hs
  filter_upwards [hev, eventually_ge_atTop 4] with m hm hm4
  have hmpos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hm4' : (4 : ℝ) ≤ m := by exact_mod_cast hm4
  have hl2 : (1 : ℝ) / 2 ≤ log 2 := by
    have h := log_two_gt_d9
    linarith
  have h4log : log 4 = 2 * log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, log_pow]
    norm_num
  have hlogm4 : 2 * log 2 ≤ log (m : ℝ) := by
    rw [← h4log]
    exact log_le_log (by norm_num) hm4'
  have hcast : ((m + 2 : ℕ) : ℝ) = (m : ℝ) + 2 := by push_cast; ring
  have hL1 : log (m : ℝ) - log 2 ≤ log (((m + 2 : ℕ) : ℝ) * log 2) := by
    rw [← log_div hmpos.ne' (by norm_num)]
    apply log_le_log (by positivity)
    rw [hcast]
    nlinarith
  have hLhalf : log (m : ℝ) / 2 ≤ log (((m + 2 : ℕ) : ℝ) * log 2) := by
    linarith
  have hhalfpos : 0 < log (m : ℝ) / 2 := by linarith
  have hLpos : 0 < log (((m + 2 : ℕ) : ℝ) * log 2) :=
    lt_of_lt_of_le hhalfpos hLhalf
  have hLη : 4 / c ≤ log (((m + 2 : ℕ) : ℝ) * log 2) ^ η :=
    hm.trans (rpow_le_rpow hhalfpos.le hLhalf hη.le)
  have h4 : c * (4 / c) = 4 := by field_simp
  have h1 : 4 ≤ c * log (((m + 2 : ℕ) : ℝ) * log 2) ^ η := by
    have h := mul_le_mul_of_nonneg_left hLη hc.le
    rwa [h4] at h
  rw [norm_eq_abs, abs_of_pos (exp_pos _), rpow_def_of_pos hmpos, log_pow]
  apply exp_le_exp.mpr
  rw [rpow_add hLpos, rpow_one]
  nlinarith [mul_le_mul_of_nonneg_left h1 hLpos.le]

end OMASummTwo142

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R40_H3_R1_H1_R1.H2 :=
  fun c η hc hη => OMASummTwo142.summ2 c η hc hη
