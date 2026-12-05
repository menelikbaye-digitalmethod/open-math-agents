import OMAReductions.R_Erdos142_erdos_142_variants_lower_R7_H1_R2_H1_R1_H1_R1

open Real

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R7_H1_R2_H1_R1_H1_R1.H2 := by
  intro B b hB hb
  have hb0 : 0 < b := by linarith
  set K : ℝ := 1 + B * 2 ^ b with hK
  have hK1 : 1 ≤ K := by have := rpow_pos_of_pos (by norm_num : (0:ℝ) < 2) b; nlinarith
  set X0 : ℝ := max 1 ((2 * K) ^ b) with hX0
  refine ⟨exp (B + X0 ^ (1 + 1 / b)), 1 / 2, 1 + 1 / b, by norm_num, by
    have : 0 < 1 / b := by positivity
    linarith, ?_⟩
  intro x hx
  by_cases hxX : x ≤ X0
  · refine ⟨0, ?_⟩
    have h1 : x ^ (1 + 1 / b) ≤ X0 ^ (1 + 1 / b) :=
      rpow_le_rpow hx hxX (by positivity)
    have h2 : 0 ≤ x ^ (1 + 1 / b) := rpow_nonneg hx _
    rw [← exp_add, ← exp_add]
    apply exp_le_exp.mpr
    simp only [Nat.cast_zero, zero_add, one_rpow, mul_one, zero_mul, add_zero]
    nlinarith
  · rw [not_le] at hxX
    have hx1 : 1 ≤ x := le_trans (le_max_left _ _) hxX.le
    have hxK : (2 * K) ^ b ≤ x := le_trans (le_max_right _ _) hxX.le
    set y : ℝ := x ^ (1 / b) with hy
    have hy0 : 0 ≤ y := rpow_nonneg hx _
    have hy1 : 1 ≤ y := one_le_rpow hx1 (by positivity)
    have hyb : y ^ b = x := by
      rw [hy, ← rpow_mul hx, one_div_mul_cancel hb0.ne', rpow_one]
    have hy2K : 2 * K ≤ y := by
      have := rpow_le_rpow (by positivity) hxK (by positivity : (0:ℝ) ≤ 1 / b)
      rwa [← rpow_mul (by positivity), mul_one_div_cancel hb0.ne', rpow_one] at this
    have hxa : x ^ (1 + 1 / b) = x * y := by
      rw [rpow_add (by linarith), rpow_one]
    refine ⟨⌊y⌋₊, ?_⟩
    have hm1 : (⌊y⌋₊ : ℝ) ≤ y := Nat.floor_le hy0
    have hm2 : y < (⌊y⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one y
    have hpow : ((⌊y⌋₊ : ℝ) + 1) ^ b ≤ 2 ^ b * x := by
      calc ((⌊y⌋₊ : ℝ) + 1) ^ b ≤ (2 * y) ^ b :=
            rpow_le_rpow (by positivity) (by linarith) hb0.le
        _ = 2 ^ b * x := by rw [mul_rpow (by norm_num) hy0, hyb]
    have hC : 0 ≤ B + X0 ^ (1 + 1 / b) := by
      have : 0 ≤ X0 ^ (1 + 1 / b) := rpow_nonneg (by positivity) _
      linarith
    rw [← exp_add, ← exp_add]
    apply exp_le_exp.mpr
    rw [hxa]
    have hfl : (y - 1) * x ≤ (⌊y⌋₊ : ℝ) * x := by nlinarith
    have : B * ((⌊y⌋₊ : ℝ) + 1) ^ b ≤ B * (2 ^ b * x) := mul_le_mul_of_nonneg_left hpow hB.le
    nlinarith
