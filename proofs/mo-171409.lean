import OMAStatements.S_mo_171409
import Mathlib
open MeasureTheory Set

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_171409.main) := by
  intro h
  obtain ⟨u, ⟨hu, hn, hm, hi, hb, hj, hc⟩, -⟩ := h (1 / 1024) (by norm_num)
  have ha : Integrable ((Icc (-1 / 16 : ℝ) (1 / 16)).indicator 1) := (integrable_indicator_iff measurableSet_Icc).2 (integrableOn_const (C := (1 : ℝ)) (by simp))
  have := integral_mono_ae hu ((ha.add hj).add (hi.const_mul 256)) (hn.mono fun x hx => by
    have := Real.self_sub_one_le_mul_log hx
    have := mul_le_mul_of_nonneg_left (le_abs_self (Real.log (u x))) hx
    have := mul_nonneg (sq_nonneg x) hx
    by_cases k : x ∈ Icc (-1 / 16 : ℝ) (1 / 16)
    · simp only [Pi.add_apply, indicator_of_mem k, Pi.one_apply]; linarith
    · simp only [Pi.add_apply, indicator_of_notMem k, zero_add]
      have : 1 ≤ 256 * x ^ 2 := by rcases not_and_or.1 k with k | k <;> push_neg at k <;> nlinarith
      nlinarith [mul_nonneg (abs_nonneg (Real.log (u x))) hx, mul_le_mul_of_nonneg_right this hx])
  have e1 := integral_add (ha.add hj) (hi.const_mul 256)
  have e2 := integral_add ha hj
  simp only [Pi.add_apply, integral_const_mul, integral_indicator_one measurableSet_Icc] at this e1 e2
  norm_num [hm, measureReal_def, Real.volume_Icc] at this e2
  linarith
