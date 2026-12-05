-- retrigger check-proof
import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R3_H1_R1_H3_R2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R3_H1_R1_H3_R2.H1 := by
  intro p e hp hne h
  have hodd : Odd p := hp.odd_of_ne_two hne
  have hmod : (1 + p ^ e) % 4 = 2 := by
    rcases h with heven | hp1
    · obtain ⟨k, rfl⟩ := heven
      have hk : k + k = k * 2 := by omega
      have hpow : p ^ (k + k) % 4 = 1 := by
        rw [hk, pow_mul]
        obtain ⟨t, ht⟩ := hodd.pow (n := k)
        have hexp : (2 * t + 1) ^ 2 = 4 * (t * t + t) + 1 := by ring
        rw [ht, hexp, Nat.add_comm, Nat.add_mul_mod_self_left]
      rw [Nat.add_mod, hpow]
    · have hpow : p ^ e % 4 = 1 := by
        induction e with
        | zero => rw [pow_zero, Nat.mod_eq_of_lt (by decide : 1 < 4)]
        | succ e ih => rw [pow_succ, Nat.mul_mod, ih, hp1]
      rw [Nat.add_mod, hpow]
  set m := 1 + p ^ e
  have hm0 : m ≠ 0 := by omega
  have h2 : 2 ∣ m := by
    rw [Nat.dvd_iff_mod_eq_zero]
    have : m % 2 = m % 4 % 2 := (Nat.mod_mod_of_dvd m (by decide : 2 ∣ 4)).symm
    rw [this, hmod]
  have h4 : ¬ 2 ^ 2 ∣ m := by
    rw [Nat.dvd_iff_mod_eq_zero, show 2 ^ 2 = 4 by decide, hmod]
    decide
  have hv : padicValNat 2 m = 1 := by
    have hle : 1 ≤ padicValNat 2 m :=
      (padicValNat_dvd_iff_le_of_ne_one (by decide : 2 ≠ 1) hm0).mp (by simpa [pow_one] using h2)
    have hlt : ¬ 2 ≤ padicValNat 2 m :=
      (padicValNat_dvd_iff_le_of_ne_one (by decide : 2 ≠ 1) hm0).not.mp h4
    omega
  rw [Nat.factorization_def _ Nat.prime_two]
  exact hv

-- retrigger check
-- retrigger check
