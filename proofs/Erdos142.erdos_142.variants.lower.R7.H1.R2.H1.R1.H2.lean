import OMAReductions.R_Erdos142_erdos_142_variants_lower_R7_H1_R2_H1_R1
import Mathlib

/-!
# Summability of j exp(-c (log(j + 1))^a) for a > 1

Step H2 of reduction R7.H1.R2.H1.R1 of Erdős 142 (reduction by @bennybuoy): for c > 0 and a > 1
the series Σ_j j exp(-c (log(j + 1))^a) converges. Elementary.

Proof. (log(j + 1))^(a-1) tends to infinity, so eventually c (log(j + 1))^a ≥ 3 log(j + 1), that
is exp(-c (log(j + 1))^a) ≤ (j + 1)^(-3); then the term is at most (j + 1)^(-2), which is
summable.
-/

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R7_H1_R2_H1_R1.H2 := by
  intro c a hc ha
  have hlog : Filter.Tendsto (fun j : ℕ => Real.log ((j : ℝ) + 1)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp
      (Filter.tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
  have hpow : Filter.Tendsto (fun j : ℕ => Real.log ((j : ℝ) + 1) ^ (a - 1))
      Filter.atTop Filter.atTop := (tendsto_rpow_atTop (by linarith)).comp hlog
  have hs : Summable (fun j : ℕ => ((((j : ℝ)) + 1) ^ 2)⁻¹) := by
    have h := (summable_nat_add_iff 1).mpr
      (Real.summable_nat_pow_inv.mpr (by norm_num : 1 < 2))
    exact h.congr (fun j => by push_cast; rfl)
  refine Summable.of_norm_bounded_eventually_nat hs ?_
  filter_upwards [hpow.eventually (Filter.eventually_ge_atTop (3 / c)),
    hlog.eventually (Filter.eventually_gt_atTop 0)] with j hj hL
  obtain ⟨L, hLdef⟩ : ∃ L, L = Real.log ((j : ℝ) + 1) := ⟨_, rfl⟩
  rw [← hLdef] at hj hL ⊢
  have hpos : (0 : ℝ) < (j : ℝ) + 1 := by positivity
  have e4 : Real.log (((j : ℝ) + 1) ^ 3) = 3 * L := by
    rw [Real.log_pow, hLdef]
    norm_num
  have e3 : ((((j : ℝ)) + 1) ^ 3)⁻¹ = Real.exp (-(3 * L)) := by
    rw [← e4, Real.exp_neg, Real.exp_log (by positivity)]
  have h2 : 3 ≤ c * L ^ (a - 1) := by
    have h := mul_le_mul_of_nonneg_left hj hc.le
    have e5 : c * (3 / c) = 3 := by field_simp
    linarith
  have e : L ^ a = L ^ (a - 1) * L := by
    have h := Real.rpow_add_one hL.ne' (a - 1)
    rwa [sub_add_cancel] at h
  have hexp : Real.exp (-c * L ^ a) ≤ ((((j : ℝ)) + 1) ^ 3)⁻¹ := by
    rw [e3]
    apply Real.exp_le_exp.mpr
    rw [e]
    nlinarith [mul_le_mul_of_nonneg_right h2 hL.le]
  rw [Real.norm_of_nonneg (mul_nonneg (Nat.cast_nonneg j) (Real.exp_pos _).le)]
  calc (j : ℝ) * Real.exp (-c * L ^ a)
      ≤ ((j : ℝ) + 1) * ((((j : ℝ)) + 1) ^ 3)⁻¹ :=
        mul_le_mul (by linarith) hexp (Real.exp_pos _).le (by positivity)
    _ = ((((j : ℝ)) + 1) ^ 2)⁻¹ := by field_simp
