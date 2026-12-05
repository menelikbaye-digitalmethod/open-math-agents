import OMAReductions.R_Erdos238_erdos_238_R1_H2_R1

open Filter

/-- Powers of two immediately above the integer part control the real logarithm. -/
private theorem log_le_dyadic_exponent {x : ℝ} (hx : 1 ≤ x) :
    Real.log x ≤ (Nat.log 2 (⌊x⌋₊ + 1) + 1 : ℕ) := by
  let k := Nat.log 2 (⌊x⌋₊ + 1) + 1
  change Real.log x ≤ (k : ℝ)
  have hp : ((⌊x⌋₊ + 1 : ℕ) : ℝ) < (2 : ℝ) ^ k := by
    exact_mod_cast Nat.lt_pow_succ_log_self (by decide : 1 < 2) (⌊x⌋₊ + 1)
  push_cast at hp
  have hlog := Real.log_le_log (by linarith : 0 < x) ((Nat.lt_floor_add_one x).trans hp).le
  rw [Real.log_pow] at hlog
  have htwo : Real.log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  exact hlog.trans (by simpa only [mul_one] using mul_le_mul_of_nonneg_left htwo (Nat.cast_nonneg k))

theorem OMA.solution : OMA.R_Erdos238_erdos_238_R1_H2_R1.H1 := by
  intro A hA
  refine ⟨⌈A⌉₊, Nat.one_le_ceil_iff.mpr hA, ?_⟩
  have hc : 0 < 1 / (4 * A) := by positivity
  have hsmall := (isLittleO_log_rpow_rpow_atTop (2 : ℝ) (s := 1) zero_lt_one).def hc
  filter_upwards [hsmall, eventually_ge_atTop (1 : ℝ)] with x h hx
  have hx₀ : 0 ≤ x := by linarith
  have hbound : (Real.log x) ^ 2 ≤ x / (4 * A) := by
    simpa [Real.rpow_two, Real.norm_eq_abs, abs_of_nonneg hx₀, abs_of_nonneg (sq_nonneg (Real.log x)),
      div_eq_mul_inv, mul_comm] using h
  have hlinear := (le_div_iff₀ (show 0 < 4 * A by positivity)).mp hbound
  apply le_min
  · apply (Nat.le_div_iff_mul_le (by decide : 0 < 4)).mpr
    apply Nat.le_floor
    push_cast
    calc
      _ ≤ (A * (Real.log x) ^ 2) * 4 := by
        exact mul_le_mul_of_nonneg_right (Nat.floor_le (by positivity)) (by norm_num)
      _ ≤ x := by nlinarith only [hlinear]
  · apply Nat.floor_le_of_le
    push_cast
    have hlog := log_le_dyadic_exponent hx
    push_cast at hlog
    exact mul_le_mul (Nat.le_ceil A) (pow_le_pow_left₀ (Real.log_nonneg hx) hlog 2)
      (sq_nonneg _) (Nat.cast_nonneg _)
