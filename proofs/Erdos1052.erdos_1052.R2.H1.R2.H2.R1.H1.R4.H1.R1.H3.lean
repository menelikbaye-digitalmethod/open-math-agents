import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H1_R4_H1_R1

/-! Exponent reduction modulo the totient of a prime preserves divisibility. -/

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H1_R4_H1_R1.H3 := by
  intro p q e hp hq hne hd
  have hc : q.Coprime p := (Nat.coprime_primes hq hp).mpr hne
  have hpow := Nat.pow_totient_mod (k := e) hp.one_lt hc
  rw [Nat.totient_prime hp] at hpow
  exact ((Nat.ModEq.add_left 1 hpow).dvd_iff (dvd_refl p)).mpr hd
