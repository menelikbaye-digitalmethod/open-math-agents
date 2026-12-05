import OMAReductions.R_Erdos90_erdos_90_variants_sawin_explicit_R1_H2_R1

/-! Numerical margin in equation (11) of Sawin, arXiv:2605.20579.
Marcus Buffett’s proof in #4192 uses rational root enclosures. Here one Taylor bound
serves all three exponentials, and the estimates keep one more decimal of the exponent.
The separating value 48.533 proves the scalar estimate through exponent 0.0141144. -/
open Real Finset

private lemma exp_lower (n j : ℕ) {t a : ℝ} (ht : 0 ≤ t)
    (h : a ≤ 2.7182818283 ^ n * ∑ i ∈ range j, t ^ i / i.factorial) :
    a ≤ exp ((n : ℝ) + t) := by
  rw [show (n : ℝ) = (n : ℕ) * (1 : ℝ) by simp, exp_add, exp_nat_mul]
  exact h.trans (mul_le_mul (pow_le_pow_left₀ (by norm_num) exp_one_gt_d9.le _)
    (sum_le_exp_of_nonneg ht j) (by positivity) (by positivity))

theorem sawin_scalar_bound {u x : ℝ} (hu : 0 ≤ u) (hU : u ≤ (197991609 * 10 ^ 109 : ℝ)^4)
    (hx : 0 ≤ x) (hx' : x ≤ 0.0141144) :
    (144 * u^(4:ℝ)⁻¹ + 1)^x <
      (1-1/72) * sqrt (2*π/exp 1) * (4028003754363836120804840523694080:ℝ)^(8:ℝ)⁻¹ /
      ((sqrt 26165522663340060)^(1/4:ℝ) * sqrt (log (sqrt 26165522663340060))) := by
  let a := u^(4:ℝ)⁻¹
  let d : ℝ := 26165522663340060
  have ha : a ≤ 197991609 * 10 ^ 109 :=
    (rpow_inv_le_iff_of_pos hu (by norm_num) (by norm_num)).2 (by simpa only [rpow_ofNat] using hU)
  have hbase : 0 < 144*a+1 := by dsimp [a]; positivity
  have hbig : log (144*a+1) ≤ 275.055325 := by
    apply (log_le_iff_le_exp hbase).2
    have h := exp_lower 275 6 (t := 0.055325) (a := 144*(197991609*10^109)+1)
      (by norm_num) (by
        rw [show (275 : ℕ) = 25*11 by decide, pow_mul]
        apply le_trans _ (mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 72004899232)
            (by norm_num : (72004899232:ℝ) ≤ 2.7182818283^25) 11) (by positivity))
        norm_num [sum_range_succ, Nat.factorial])
    have cap : 144*a+1 ≤ 144*(197991609*10^109)+1 := by linarith only [ha]
    rw [show (275.055325 : ℝ) = (275:ℕ) + 0.055325 by norm_num]
    exact cap.trans h
  have hexp : exp (275.055325 * 0.0141144) < 48.533 := by
    have h := exp_lower 0 6 (t := 0.11775912082) (a := 1.1249725)
      (by norm_num) (by norm_num [sum_range_succ, Nat.factorial])
    rw [show (275.055325 * 0.0141144 : ℝ) = 4 * 1 - 0.11775912082 by norm_num,
      exp_sub, ← Nat.cast_ofNat (n := 4), exp_nat_mul]
    apply (div_lt_iff₀ (exp_pos _)).2
    exact (pow_le_pow_left₀ (exp_pos 1).le exp_one_lt_d9.le 4).trans_lt
      ((by norm_num : (2.7182818286:ℝ)^4 < 48.533*1.1249725).trans_le
        (mul_le_mul_of_nonneg_left (by simpa using h) (by norm_num)))
  have lhs : (144*a+1)^x < 48.533 := by
    rw [rpow_def_of_pos hbase]
    exact (exp_le_exp.mpr (mul_le_mul hbig hx' hx (by norm_num))).trans_lt hexp
  have rt : 1.5203468 ≤ sqrt (2*π/exp 1) := by
    apply le_sqrt_of_sq_le
    apply (le_div_iff₀ (exp_pos _)).2
    linarith [mul_le_mul_of_nonneg_left exp_one_lt_d9.le
      (by norm_num : 0 ≤ (1.5203468:ℝ)^2), pi_gt_d20]
  have B : 15872.167 ≤ (4028003754363836120804840523694080:ℝ)^(8:ℝ)⁻¹ :=
    (le_rpow_inv_iff_of_pos (by norm_num) (by norm_num) (by norm_num)).2 (by norm_num)
  have hs : sqrt d ≤ 161757605 := sqrt_le_iff.mpr (by norm_num [d])
  have quarter : (sqrt d)^(1/4:ℝ) ≤ 112.775868 := by
    rw [one_div, rpow_inv_le_iff_of_pos (sqrt_nonneg _) (by norm_num) (by norm_num)]
    exact hs.trans (by norm_num)
  have loghi : log (sqrt d) ≤ 18.901610 := by
    apply (log_le_iff_le_exp (sqrt_pos.2 (by norm_num [d]))).2
    have h := exp_lower 18 12 (t := 0.901610) (a := 161757605)
      (by norm_num) (by norm_num [sum_range_succ, Nat.factorial])
    exact hs.trans (by norm_num1 at h ⊢; exact h)
  have rlog : sqrt (log (sqrt d)) ≤ 4.347599 :=
    sqrt_le_iff.mpr ⟨by norm_num, loghi.trans (by norm_num)⟩
  apply lhs.trans
  apply (lt_div_iff₀ (mul_pos (rpow_pos_of_pos (sqrt_pos.2 (by norm_num [d])) _)
    (sqrt_pos.2 (log_pos ((Real.lt_sqrt (by norm_num)).2 (by norm_num [d])))))).2
  exact (mul_le_mul_of_nonneg_left (mul_le_mul quarter rlog (sqrt_nonneg _) (by norm_num))
    (by norm_num : (0:ℝ) ≤ 48.533)).trans_lt
      ((by norm_num : (48.533:ℝ)*(112.775868*4.347599) < (1-1/72)*1.5203468*15872.167).trans_le
        (mul_le_mul (mul_le_mul_of_nonneg_left rt (by norm_num)) B (by norm_num) (by positivity)))

theorem OMA.solution : OMA.R_Erdos90_erdos_90_variants_sawin_explicit_R1_H2_R1.H2 := by
  apply sawin_scalar_bound <;> norm_num
