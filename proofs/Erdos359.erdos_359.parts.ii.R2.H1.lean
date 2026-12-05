import OMAReductions.R_Erdos359_erdos_359_parts_ii_R2
import Mathlib

-- Step Erdos359.erdos_359.parts.ii.R2.H1: hypothesis H1 of reduction Erdos359.erdos_359.parts.ii.R2
-- Credit: @muhuuh
-- A(k) ~ k log k / log log k gives A = O(k log k / log log k) = O(k log k) (log log k ≥ 1 for k ≥ 16),
-- and k log k = o(k · k^c) = o(k^(1+c)) since log = o(x^c); hence A(k)/k^(1+c) → 0.

open Filter Asymptotics

namespace OMA.B1Erdos359

theorem loglog_ge_one (k : ℕ) (hk : 16 ≤ k) : 1 ≤ Real.log (Real.log k) := by
  have hk' : (16 : ℝ) ≤ k := by exact_mod_cast hk
  have h16 : Real.log 16 = 4 * Real.log 2 := by
    rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]
    norm_num
  have hl2 := Real.log_two_gt_d9
  have he := Real.exp_one_lt_d9
  norm_num at hl2 he
  have hlk : Real.log 16 ≤ Real.log k := Real.log_le_log (by norm_num) hk'
  have hpos : 0 < Real.log k := by linarith
  rw [← Real.log_exp 1]
  exact Real.log_le_log (Real.exp_pos 1) (by linarith)

end OMA.B1Erdos359

theorem OMA.solution : OMA.R_Erdos359_erdos_359_parts_ii_R2.H1 := by
  intro h A hA c hc
  have hequiv := h A hA
  have hg : (fun k : ℕ ↦ (k : ℝ) * (k : ℝ).log / (k : ℝ).log.log) =O[atTop]
      (fun k : ℕ ↦ (k : ℝ) * (k : ℝ).log) := by
    refine IsBigO.of_bound 1 ?_
    filter_upwards [eventually_ge_atTop 16] with k hk
    have hll := OMA.B1Erdos359.loglog_ge_one k hk
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
    have hlog0 : 0 ≤ Real.log (k : ℝ) := Real.log_nonneg hk1
    have hnum : 0 ≤ (k : ℝ) * Real.log k := mul_nonneg (by linarith) hlog0
    rw [one_mul, Real.norm_of_nonneg hnum, Real.norm_of_nonneg (div_nonneg hnum (by linarith))]
    exact div_le_self hnum hll
  have hlog : (fun k : ℕ ↦ Real.log (k : ℝ)) =o[atTop] (fun k : ℕ ↦ (k : ℝ) ^ c) :=
    (isLittleO_log_rpow_atTop hc).comp_tendsto tendsto_natCast_atTop_atTop
  have hkl : (fun k : ℕ ↦ (k : ℝ) * Real.log (k : ℝ)) =o[atTop]
      (fun k : ℕ ↦ (k : ℝ) * (k : ℝ) ^ c) :=
    (isBigO_refl (fun k : ℕ ↦ (k : ℝ)) atTop).mul_isLittleO hlog
  have heq : (fun k : ℕ ↦ (k : ℝ) * (k : ℝ) ^ c) =ᶠ[atTop] (fun k : ℕ ↦ (k : ℝ) ^ (1 + c)) := by
    filter_upwards [eventually_ge_atTop 1] with k hk
    have hkpos : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
    rw [Real.rpow_add hkpos, Real.rpow_one]
  have hfin : (fun k : ℕ ↦ (A k : ℝ)) =o[atTop] (fun k : ℕ ↦ (k : ℝ) ^ (1 + c)) :=
    hequiv.isBigO.trans_isLittleO
      (hg.trans_isLittleO (hkl.congr' (EventuallyEq.refl _ _) heq))
  exact hfin.tendsto_div_nhds_zero
