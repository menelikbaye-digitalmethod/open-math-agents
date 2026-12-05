import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R1_H2_R2_H2_R2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R1_H2_R2_H2_R2.H2 := by
  intro p e hp hne hp3 hodd
  obtain ⟨k, rfl⟩ := hodd
  have hsq : p ^ 2 % 4 = 1 := by
    rw [pow_two, Nat.mul_mod, hp3]
  have hpow : (p ^ 2) ^ k % 4 = 1 := by
    induction k with
    | zero => rw [pow_zero, Nat.mod_eq_of_lt (by decide : 1 < 4)]
    | succ k ih => rw [pow_succ, Nat.mul_mod, ih, hsq]
  have he : p ^ (2 * k + 1) % 4 = 3 := by
    have hk : 2 * k + 1 = 1 + 2 * k := by omega
    rw [hk, pow_add, pow_one, pow_mul, Nat.mul_mod, hp3, hpow]
  have hmod : (1 + p ^ (2 * k + 1)) % 4 = 0 := by
    rw [Nat.add_mod, he]
  set m := 1 + p ^ (2 * k + 1)
  have hm0 : m ≠ 0 := by omega
  have h4 : 2 ^ 2 ∣ m := by
    rw [Nat.dvd_iff_mod_eq_zero, show 2 ^ 2 = 4 by decide, hmod]
  have hv : 2 ≤ padicValNat 2 m :=
    (padicValNat_dvd_iff_le_of_ne_one (by decide : 2 ≠ 1) hm0).mp h4
  rw [Nat.factorization_def _ Nat.prime_two]
  exact hv

-- retrigger check
