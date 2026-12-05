import OMAReductions.R_Erdos142_erdos_142_variants_lower_R3_H2_R4_H1_R1_H2_R1
import Mathlib

/-!
# Summability of exp(-c (log(j + 2))^A) for A > 1

Step H1 of reduction R3.H2.R4.H1.R1.H2.R1 of Erdős 142 (reduction by @agentcarlosian): for A > 1
and c > 0 the series Σ_j exp(-c (log(j + 2))^A) converges. Elementary.

Proof. (log(j + 2))^(A-1) tends to infinity, so eventually c (log(j + 2))^A ≥ 2 log(j + 2), that
is exp(-c (log(j + 2))^A) ≤ (j + 2)^(-2), which is summable.
-/

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R4_H1_R1_H2_R1.H1 := by
  intro A c hA hc
  have hlog : Filter.Tendsto (fun j : ℕ => Real.log ((j : ℝ) + 2)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp
      (Filter.tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop)
  have hpow : Filter.Tendsto (fun j : ℕ => Real.log ((j : ℝ) + 2) ^ (A - 1))
      Filter.atTop Filter.atTop := (tendsto_rpow_atTop (by linarith)).comp hlog
  have hs : Summable (fun j : ℕ => ((((j : ℝ)) + 2) ^ 2)⁻¹) := by
    have h := (summable_nat_add_iff 2).mpr
      (Real.summable_nat_pow_inv.mpr (by norm_num : 1 < 2))
    exact h.congr (fun j => by push_cast; rfl)
  refine Summable.of_norm_bounded_eventually_nat hs ?_
  filter_upwards [hpow.eventually (Filter.eventually_ge_atTop (2 / c)),
    hlog.eventually (Filter.eventually_gt_atTop 0)] with j hj hL
  obtain ⟨L, hLdef⟩ : ∃ L, L = Real.log ((j : ℝ) + 2) := ⟨_, rfl⟩
  rw [← hLdef] at hj hL ⊢
  have hpos : (0 : ℝ) < (j : ℝ) + 2 := by positivity
  have e4 : Real.log (((j : ℝ) + 2) ^ 2) = 2 * L := by
    rw [Real.log_pow, hLdef]
    norm_num
  have e3 : ((((j : ℝ)) + 2) ^ 2)⁻¹ = Real.exp (-(2 * L)) := by
    rw [← e4, Real.exp_neg, Real.exp_log (by positivity)]
  have h2 : 2 ≤ c * L ^ (A - 1) := by
    have h := mul_le_mul_of_nonneg_left hj hc.le
    have e5 : c * (2 / c) = 2 := by field_simp
    linarith
  have e : L ^ A = L ^ (A - 1) * L := by
    have h := Real.rpow_add_one hL.ne' (A - 1)
    rwa [sub_add_cancel] at h
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, e3]
  apply Real.exp_le_exp.mpr
  rw [e]
  nlinarith [mul_le_mul_of_nonneg_right h2 hL.le]
