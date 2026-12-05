import OMAReductions.R_mse_1416221_R1_H2_R1_H1_R1

-- Step mse-1416221.R1.H2.R1.H1.R1.H1: hypothesis H1 of reduction mse-1416221.R1.H2.R1.H1.R1
-- Credit: @brunopjacob
-- H1 := 

theorem OMA.solution : OMA.R_mse_1416221_R1_H2_R1_H1_R1.H1 := by
  intro h q hq hq2 hdvd
  have hM : mersenne q = 2 ^ q - 1 := rfl
  rw [hM] at hdvd ⊢
  apply h q hq hq2
  have h2q : 8 ≤ 2 ^ q := by
    calc 8 = 2 ^ 3 := by norm_num
      _ ≤ 2 ^ q := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hexp : 2 ^ q - 1 - 1 = 2 * (2 ^ (q - 1) - 1) := by
    have h1 : 2 ^ q = 2 * 2 ^ (q - 1) := by
      rw [← pow_succ']
      congr 1
      omega
    have h2 : 1 ≤ 2 ^ (q - 1) := Nat.one_le_two_pow
    omega
  rw [hexp, pow_mul, show (3 : ℕ) ^ 2 = 9 by norm_num] at hdvd
  have hpos : 1 ≤ 9 ^ (2 ^ (q - 1) - 1) := Nat.one_le_pow _ _ (by norm_num)
  have hmod : 1 ≡ 9 ^ (2 ^ (q - 1) - 1) [MOD 2 ^ q - 1] := (Nat.modEq_iff_dvd' hpos).mpr hdvd
  have h1 : 9 ^ (2 ^ (q - 1) - 1) % (2 ^ q - 1) = 1 % (2 ^ q - 1) := hmod.symm
  rw [h1]
  exact Nat.mod_eq_of_lt (by omega)
