import OMAReductions.R_oeis_a131613_R1_H1_R1

/-! `3 ^ 500 % 10000 = 1`, so the last 4 digits of `3 ^ k` depend only on `k % 500`; check each class. -/

set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_oeis_a131613_R1_H1_R1.H2 := by
  intro k hk _ hr
  have h3 : 10000 ≤ 3 ^ k := (show 10000 ≤ 3 ^ 9 by norm_num).trans (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hp : 3 ^ k % 10000 = 3 ^ (k % 500) % 10000 := by
    conv_lhs => rw [← Nat.div_add_mod k 500, pow_add, pow_mul, Nat.mul_mod, Nat.pow_mod,
      show 3 ^ 500 % 10000 = 1 by decide +kernel]
    simp
  have hl := Nat.mod_lt k (show 500 > 0 by norm_num)
  generalize 3 ^ k = x at *
  generalize k % 500 = r at *
  rw [Nat.digits_def' (by norm_num) (by omega), Nat.digits_def' (by norm_num) (by omega),
    Nat.digits_def' (by norm_num) (by omega), Nat.digits_def' (by norm_num) (by omega)]
  interval_cases r <;> revert hr hp <;> norm_num <;> omega
