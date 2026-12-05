import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R2_H2_R2

-- Step Erdos1052.erdos_1052.R1.H2.R2.H2.R2.H2
-- Credit: @josephcsoti
-- 1 + 5^e is 2 modulo 4 for every e.

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R2_H2_R2.H2 := by
  intro n hn h5
  refine ⟨Nat.mem_primeFactors.mpr ⟨by norm_num, h5, hn.2.ne'⟩, ?_⟩
  have hpow : ∀ k : ℕ, 5 ^ k % 4 = 1 := by
    intro k
    induction k with
    | zero => norm_num
    | succ k ih => rw [pow_succ, Nat.mul_mod, ih]
  have h4 : (1 + 5 ^ n.factorization 5) % 4 = 2 := by
    have := hpow (n.factorization 5)
    omega
  have hne : 1 + 5 ^ n.factorization 5 ≠ 0 := by omega
  have hiff := fun k => Nat.Prime.pow_dvd_iff_le_factorization (k := k) Nat.prime_two hne
  have hlo : 1 ≤ (1 + 5 ^ n.factorization 5).factorization 2 := by
    refine (hiff 1).mp ?_
    rw [pow_one]
    exact Nat.dvd_of_mod_eq_zero (by omega)
  have hhi : ¬ 2 ≤ (1 + 5 ^ n.factorization 5).factorization 2 := by
    intro h
    have hd : 2 ^ 2 ∣ 1 + 5 ^ n.factorization 5 := (hiff 2).mpr h
    have := Nat.mod_eq_zero_of_dvd hd
    norm_num at this
    omega
  omega
