import OMAReductions.R_oeis_a068494_R1

theorem OMA.solution : OMA.R_oeis_a068494_R1.H2 := by
  intro n _ hnonfree hmod
  rw [Nat.squarefree_iff_prime_squarefree] at hnonfree
  push Not at hnonfree
  obtain ⟨p, hp, hpp⟩ := hnonfree
  have ht := Nat.totient_dvd_of_dvd hpp
  rw [Nat.totient_mul_of_prime_of_dvd hp (dvd_refl p)] at ht
  have hpt : p ∣ n.totient := (dvd_mul_right p _).trans ht
  have hpn : p ∣ n := (dvd_mul_right p p).trans hpp
  have hrem : p ∣ n % n.totient :=
    (Nat.dvd_add_right (dvd_mul_of_dvd_left hpt (n / n.totient))).mp
      (by rw [add_comm, Nat.mod_add_div]; exact hpn)
  exact (hp.ne_one (Nat.dvd_one.mp (hmod ▸ hrem))).elim
