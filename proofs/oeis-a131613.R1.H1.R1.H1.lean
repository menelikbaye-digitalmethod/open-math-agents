import OMAReductions.R_oeis_a131613_R1_H1_R1

/-! `3 ^ 100 % 1000 = 1`, so the last 3 digits of `3 ^ k` depend only on `k % 100`; check each class. -/

theorem OMA.solution : OMA.R_oeis_a131613_R1_H1_R1.H1 := by
  intro k hk _ hr
  have h3 : 1000 ≤ 3 ^ k := (show 1000 ≤ 3 ^ 7 by norm_num).trans (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hp : 3 ^ k % 1000 = 3 ^ (k % 100) % 1000 := by
    conv_lhs => rw [← Nat.div_add_mod k 100, pow_add, pow_mul, Nat.mul_mod, Nat.pow_mod,
      show 3 ^ 100 % 1000 = 1 by decide +kernel]
    simp
  generalize k % 100 = r at hr hp
  have hd : 9 = 3 ^ r % 1000 % 10 ∨ 9 = 3 ^ r % 1000 / 10 % 10 ∨ 9 = 3 ^ r % 1000 / 10 / 10 % 10 := by
    clear hp; revert r; decide +kernel
  generalize 3 ^ r = z at hd hp
  generalize 3 ^ k = x at h3 hp ⊢
  rw [Nat.digits_def' (by norm_num) (by omega), Nat.digits_def' (by norm_num) (by omega),
    Nat.digits_def' (by norm_num) (by omega)]
  simp only [List.mem_cons]
  omega
