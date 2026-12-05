import OMAStatements.S_mo_371365
import Mathlib
open OMA.S_mo_371365 Filter Topology
private theorem hr (k : ℤ) (h : k ≠ 0) : 1 ≤ rate k := by
  simp only [rate, if_neg h, le_add_iff_nonneg_left]; positivity

theorem OMA.solution : type_of% @OMA.S_mo_371365.main := by
  intro c hc hs
  constructor
  · constructor
    · intro h; funext k; by_cases hk : k = 0
      · simpa [hk, uniform] using hc
      · have hn : rate k ≠ 0 := by linarith [hr k hk]
        simpa [uniform, hk] using (mul_eq_zero.mp (h k)).resolve_left (Complex.ofReal_ne_zero.mpr hn)
    · rintro rfl k; by_cases h : k = 0 <;> simp [uniform, rate, h]
  · apply squeeze_zero' (Eventually.of_forall fun t => tsum_nonneg fun k => norm_nonneg _)
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      have H (k : ℤ) : ‖flow c t k - uniform k‖ ≤ Real.exp (-t) * ‖c k‖ := by
        by_cases hk : k = 0
        · simp [hk, flow, uniform, rate, hc, Real.exp_nonneg]
        · simp only [flow, uniform, if_neg hk, sub_zero, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
          apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
          apply Real.exp_le_exp.mpr
          nlinarith [mul_nonneg (sub_nonneg.mpr (hr k hk)) ht]
      have S := hs.mul_left (Real.exp (-t))
      exact (Summable.tsum_le_tsum H (Summable.of_nonneg_of_le (fun k => norm_nonneg _) H S) S).trans_eq (tsum_mul_left)
    · simpa using (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).mul_const (∑' k, ‖c k‖)
