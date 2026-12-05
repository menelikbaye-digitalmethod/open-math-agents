import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R4_H1_R1_H1_R2

-- Step Erdos1052.erdos_1052.R2.H2.R4.H1.R1.H1.R2.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R2.H2.R4.H1.R1.H1.R2
-- Credit: @josusanmartin
-- y is divisible by 3 because 2 ^ k - 1 is odd, T 3 = 3 T 4 = 12 by multiplicativity, and T never vanishes on positive integers by strong induction.

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R4_H1_R1_H1_R2.H1 := by
  intro T hT2 hTp k hk y r
  have hy : y = 2 ^ (2 ^ k - 1 : ℕ) + 1 := rfl
  clear_value y
  have h3 : T 3 = 12 := by
    rw [hTp 3 (by norm_num) (by norm_num), show (1 + 3 : ℕ) = 2 * 2 by norm_num, map_mul, hT2]
  have hpos : ∀ n, 0 < n → T n ≠ 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
    intro hn
    rcases Nat.lt_or_ge n 2 with h | h
    · have h1 : n = 1 := by omega
      rw [h1, map_one]
      norm_num
    · by_cases hpr : n.Prime
      · rcases hpr.eq_two_or_odd' with h2 | hodd
        · rw [h2, hT2]
          norm_num
        · obtain ⟨t, ht⟩ := hodd
          rw [hTp n hpr (by omega)]
          have he : 1 + n = 2 * ((1 + n) / 2) := by omega
          have hm := map_mul T 2 ((1 + n) / 2)
          rw [← he, hT2] at hm
          rw [hm]
          exact mul_ne_zero (by omega) (mul_ne_zero (by norm_num) (ih _ (by omega) (by omega)))
      · have hlt : n.minFac < n := (Nat.not_prime_iff_minFac_lt h).mp hpr
        have hp2 : 2 ≤ n.minFac := (Nat.minFac_prime (by omega)).two_le
        have hdec : n = n.minFac * (n / n.minFac) := (Nat.mul_div_cancel' (Nat.minFac_dvd n)).symm
        have hm := map_mul T n.minFac (n / n.minFac)
        rw [← hdec] at hm
        rw [hm]
        have hq : 0 < n / n.minFac := Nat.div_pos (Nat.minFac_le (by omega)) (by omega)
        have hq2 : n / n.minFac < n := Nat.div_lt_self (by omega) (by omega)
        exact mul_ne_zero (ih _ hlt (by omega)) (ih _ hq2 hq)
  have hev : 2 ∣ 2 ^ k := dvd_pow_self 2 (by omega)
  obtain ⟨t, ht⟩ := hev
  have h1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  have hs : 2 ^ k - 1 = 2 * (t - 1) + 1 := by omega
  have hmod : (2 ^ (2 * (t - 1) + 1) + 1) % 3 = 0 := by
    rw [pow_succ, pow_mul, Nat.add_mod, Nat.mul_mod, Nat.pow_mod]
    norm_num
  rw [← hs, ← hy] at hmod
  have hy1 : 1 ≤ y := by rw [hy]; exact Nat.le_add_left 1 _
  have hy3 : y = 3 * (y / 3) := by omega
  have hyp : 0 < y / 3 := by omega
  have hm := map_mul T 3 (y / 3)
  rw [← hy3, h3] at hm
  rw [hm, Nat.factorization_mul (by norm_num) (hpos _ hyp), Finsupp.add_apply]
