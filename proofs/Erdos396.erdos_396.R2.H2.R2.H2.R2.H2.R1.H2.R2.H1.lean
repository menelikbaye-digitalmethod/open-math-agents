import OMAReductions.R_Erdos396_erdos_396_R2_H2_R2_H2_R2_H2_R1_H2_R2

-- Step Erdos396.erdos_396.R2.H2.R2.H2.R2.H2.R1.H2.R2.H1: hypothesis H1 of reduction Erdos396.erdos_396.R2.H2.R2.H2.R2.H2.R1.H2.R2
-- Credit: @dogaozden

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R2_H2_R1_H2_R2.H1 := by
  intro p n i hp hip hin hdvd hcarry
  obtain ⟨j, hj1, hj⟩ := hcarry
  obtain ⟨q, hq⟩ := hdvd
  have hpos : 0 < p := hp.pos
  have hn : n = p * q + i := by omega
  have hq' : (n - i) / p = q := by simp_all
  rw [hq'] at hj
  refine ⟨j + 1, by omega, ?_⟩
  have hmod : n % (p * p ^ j) = n % p + p * (n / p % p ^ j) := Nat.mod_mul
  have h1 : n % p = i := by
    rw [hn, show p * q + i = i + p * q by ring, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hip]
  have h2 : n / p = q := by
    rw [hn, show p * q + i = i + p * q by ring, Nat.add_mul_div_left _ _ hpos, Nat.div_eq_of_lt hip,
      Nat.zero_add]
  rw [pow_succ', hmod, h1, h2]
  nlinarith

