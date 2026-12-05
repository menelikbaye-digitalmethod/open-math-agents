import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R2.H1 := by
  intro u v q huv hq hmod hu hv
  have aux (k : ℕ) (hk : q ∣ 1 + 2 ^ k) : orderOf ((2 : ZMod q)^2) ∣ k := by
    apply orderOf_dvd_iff_pow_eq_one.mpr
    have h := (ZMod.natCast_eq_zero_iff _ _).2 hk
    push_cast at h
    rw [pow_right_comm]
    linear_combination ((2 : ZMod q)^k - 1) * h
  have h := Nat.dvd_gcd (aux u hu) (aux v hv)
  rw [huv.gcd_eq_one, Nat.dvd_one, orderOf_eq_one_iff] at h
  have hz : ((3 : ℕ) : ZMod q) = 0 := by push_cast; linear_combination h
  have := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).1 ((ZMod.natCast_eq_zero_iff _ _).1 hz)
  omega
