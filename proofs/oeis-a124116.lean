import OMAStatements.S_oeis_a124116

-- Dickson with forms x + 10^(i+1); input 1 is admissible for primes dividing 10, input 0 otherwise.
theorem OMA.solution : type_of% @OMA.S_oeis_a124116.main := by
  intro d n hn
  obtain ⟨x, hx, h⟩ := d n 1 (fun i => 10 ^ (i.1 + 1)) (by simp) (fun p hp => by
    rw [Nat.prime_iff_prime_int] at hp
    by_cases h : (p:ℤ) ∣ 10
    exacts [⟨1, fun i e => hp.not_dvd_one (by simpa [dvd_add_left (dvd_pow h i.1.succ_ne_zero)] using e)⟩,
      ⟨0, fun i e => by simp_all [hp.dvd_pow_iff_dvd]⟩]) 0
  exact ⟨_, hn, Nat.sInf_mem ⟨x, hx, by
    rintro (_|k) h1 h2
    · omega
    obtain ⟨q, hq, e⟩ := h ⟨_, h2⟩
    convert hq
    zify
    simpa using e⟩, fun _ => Nat.sInf_le⟩
