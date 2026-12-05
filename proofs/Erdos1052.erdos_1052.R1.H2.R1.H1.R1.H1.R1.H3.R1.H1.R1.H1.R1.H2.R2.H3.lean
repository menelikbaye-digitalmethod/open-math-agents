import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R2

/-! Shortens #44196 by keeping the arithmetic in `Nat.ModEq`. -/

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R2.H3 := by
  intro p k h₃ hp hs
  by_contra hk
  have h := ((Nat.ModEq.pow_totient
    ((Nat.coprime_primes Nat.prime_two hp).mpr (by omega))).mul_right (p - 1)).add_right 1
  rw [Nat.totient_prime hp, one_mul, Nat.sub_add_cancel hp.pos] at h
  have := (Nat.prime_dvd_prime_iff_eq hp (hs (p - 1) (by omega))).mp
    ((h.dvd_iff dvd_rfl).mpr dvd_rfl)
  have := Nat.mul_le_mul_right (p - 1) (Nat.le_self_pow (by omega : p - 1 ≠ 0) 2)
  omega

