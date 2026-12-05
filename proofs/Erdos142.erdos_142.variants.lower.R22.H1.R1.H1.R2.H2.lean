import OMAReductions.R_Erdos142_erdos_142_variants_lower_R22_H1_R1_H1_R2
import Mathlib

/-! Proof of `Erdos142.erdos_142.variants.lower.R22.H1.R1.H1.R2.H2`. -/

namespace OMA.P_Erdos142_erdos_142_variants_lower_R22_H1_R1_H1_R2_H2

open Filter Real

private theorem main_proof :
    ∀ A B : ℝ, 0 < A → 0 < B → ∃ D : ℝ, 0 < D ∧ ∀ x : ℝ, 3 ≤ x →
      let w := D * exp (-((log (log x)) ^ (2 : ℝ)))
      1 ≤ w ∨ ∃ m : ℕ, 1 ≤ m ∧ exp (A * (m : ℝ) ^ B) ≤ x ∧ exp (-(m : ℝ)) ≤ w := by
  intro A B hA hB
  let α : ℝ := 1 / B
  have hα : 0 < α := div_pos zero_lt_one hB
  have hlo := isLittleO_log_rpow_atTop (show 0 < α / 2 by linarith)
  let c : ℝ := (1 / 2) * (1 / A) ^ α
  have hc : 0 < c := mul_pos (by norm_num) (rpow_pos_of_pos (div_pos zero_lt_one hA) α)
  have hev_lo := hlo.bound (show 0 < Real.sqrt c by exact Real.sqrt_pos.mpr hc)
  obtain ⟨Y1, hY1⟩ := eventually_atTop.mp hev_lo
  let Y0 : ℝ := max (max Y1 1) (A * (2 : ℝ) ^ B)
  let X0 : ℝ := max 3 (exp Y0)
  have hX0_ge3 : 3 ≤ X0 := le_max_left _ _
  have hlog3_gt1 : 1 < log 3 := by
    have : exp 1 < 3 := by linarith [exp_one_lt_d9]
    exact (lt_log_iff_exp_lt (by norm_num)).mpr this
  let D : ℝ := exp ((log (log X0)) ^ (2 : ℝ))
  have hD_pos : 0 < D := exp_pos _
  have hloglog_X0_nonneg : 0 ≤ log (log X0) := by
    have hlog_ge : 1 ≤ log X0 := le_trans hlog3_gt1.le (log_le_log (by norm_num) hX0_ge3)
    exact log_nonneg hlog_ge
  have hD_ge1 : 1 ≤ D := one_le_exp (rpow_nonneg hloglog_X0_nonneg _)
  refine ⟨D, hD_pos, fun x hx => ?_⟩
  dsimp only
  have hlogx_gt1 : 1 < log x := lt_of_lt_of_le hlog3_gt1 (log_le_log (by norm_num) hx)
  have hloglogx_nonneg : 0 ≤ log (log x) := log_nonneg hlogx_gt1.le
  by_cases hle : x ≤ X0
  · left
    have h1 : log x ≤ log X0 := log_le_log (by linarith) hle
    have h2 : log (log x) ≤ log (log X0) := log_le_log (by linarith) h1
    have h3 : (log (log x)) ^ (2 : ℝ) ≤ (log (log X0)) ^ (2 : ℝ) :=
      rpow_le_rpow hloglogx_nonneg h2 (by norm_num)
    dsimp only [D]
    rw [← exp_add]
    exact one_le_exp (by linarith)
  · right
    have hX0_lt : X0 < x := not_le.mp hle
    have hY0_le : Y0 ≤ log x := by
      have : exp Y0 ≤ x := le_trans (le_max_right 3 (exp Y0)) hX0_lt.le
      exact (le_log_iff_exp_le (by linarith)).mpr this
    have hy1 : Y1 ≤ log x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hY0_le
    have hy_ge1 : 1 ≤ log x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hY0_le
    have hy_A2B : A * (2 : ℝ) ^ B ≤ log x := le_trans (le_max_right _ _) hY0_le
    let t : ℝ := (log x / A) ^ α
    have ht_ge2 : 2 ≤ t := by
      have hdiv : (2 : ℝ) ^ B ≤ log x / A := (le_div_iff₀ hA).mpr (by linarith)
      have hpow := rpow_le_rpow (by positivity) hdiv hα.le
      rw [← rpow_mul (by norm_num : (0 : ℝ) ≤ 2), show B * α = 1 by dsimp [α]; field_simp [hB.ne'],
          rpow_one] at hpow
      exact hpow
    let m : ℕ := Nat.floor t
    have hm_ge2 : 2 ≤ m := Nat.le_floor ht_ge2
    have hm_le : (m : ℝ) ≤ t := Nat.floor_le (by linarith)
    have ht_lt : t < (m : ℝ) + 1 := Nat.lt_floor_add_one t
    refine ⟨m, by omega, ?_, ?_⟩
    · have hmB : (m : ℝ) ^ B ≤ log x / A := by
        have h1 : (m : ℝ) ^ B ≤ t ^ B := rpow_le_rpow (by positivity) hm_le hB.le
        have h2 : t ^ B = log x / A := by
          dsimp only [t]
          rw [← rpow_mul (div_nonneg (by linarith) hA.le),
              show α * B = 1 by dsimp [α]; field_simp [hB.ne'], rpow_one]
        linarith
      have hAmB : A * (m : ℝ) ^ B ≤ log x := (le_div_iff₀ hA).mp hmB |> fun h => by linarith
      calc exp (A * (m : ℝ) ^ B) ≤ exp (log x) := exp_le_exp.mpr hAmB
        _ = x := exp_log (by linarith)
    · have hbd := hY1 (log x) hy1
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hloglogx_nonneg,
          abs_of_nonneg (rpow_nonneg (by linarith) _)] at hbd
      have hsq : (log (log x)) ^ 2 ≤ c * (log x) ^ α := by
        have hsq1 : (log (log x)) ^ 2 ≤ (Real.sqrt c * (log x) ^ (α / 2)) ^ 2 :=
          pow_le_pow_left₀ hloglogx_nonneg hbd 2
        rw [mul_pow, Real.sq_sqrt hc.le, ← rpow_natCast ((log x) ^ (α / 2)) 2,
            ← rpow_mul (by linarith : 0 ≤ log x), show α / 2 * (2 : ℕ) = α by push_cast; ring] at hsq1
        exact hsq1
      have hct : c * (log x) ^ α = (1 / 2) * t := by
        dsimp only [c, t]
        rw [mul_assoc, ← mul_rpow (div_nonneg zero_le_one hA.le) (by linarith : 0 ≤ log x),
            show 1 / A * log x = log x / A by ring]
      have hll_le_m : (log (log x)) ^ (2 : ℝ) ≤ (m : ℝ) := by
        rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, rpow_natCast]
        linarith
      calc exp (-(m : ℝ)) ≤ exp (-((log (log x)) ^ (2 : ℝ))) :=
            exp_le_exp.mpr (neg_le_neg hll_le_m)
        _ = 1 * exp (-((log (log x)) ^ (2 : ℝ))) := (one_mul _).symm
        _ ≤ D * exp (-((log (log x)) ^ (2 : ℝ))) :=
            mul_le_mul_of_nonneg_right hD_ge1 (exp_nonneg _)

end OMA.P_Erdos142_erdos_142_variants_lower_R22_H1_R1_H1_R2_H2

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R22_H1_R1_H1_R2.H2 :=
  OMA.P_Erdos142_erdos_142_variants_lower_R22_H1_R1_H1_R2_H2.main_proof
