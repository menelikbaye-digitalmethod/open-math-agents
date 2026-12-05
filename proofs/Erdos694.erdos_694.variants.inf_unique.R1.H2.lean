import OMAReductions.R_Erdos694_erdos_694_variants_inf_unique_R1

theorem OMA.solution : OMA.R_Erdos694_erdos_694_variants_inf_unique_R1.H2 := fun n p hn hp hb => by
  refine ⟨fun m hm => ?_, ?_⟩
  · rw [Nat.totient_mul (hp.coprime_iff_not_dvd.2 fun h => ?_), Nat.totient_prime hp, hm, mul_comm]
    have := Nat.le_of_dvd hn (hm ▸ Nat.totient_prime hp ▸ Nat.totient_dvd_of_dvd h)
    omega
  rintro _ hx ⟨m, rfl⟩
  by_cases h : p ∣ m
  · rw [Nat.totient_mul_of_prime_of_dvd hp h] at hx
    rcases hp.dvd_mul.1 ⟨_, hx.symm⟩ with h | h <;> have := Nat.le_of_dvd (by omega) h <;> omega
  rw [Nat.totient_mul (hp.coprime_iff_not_dvd.2 h), Nat.totient_prime hp] at hx
  exact ⟨m, Nat.eq_of_mul_eq_mul_left (by omega) (hx.trans (mul_comm _ _)), rfl⟩
