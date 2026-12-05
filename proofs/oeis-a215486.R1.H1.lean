import OMAReductions.R_oeis_a215486_R1
theorem OMA.solution : OMA.R_oeis_a215486_R1.H1 := fun n _ _ _ s h => by
  obtain ⟨p, hp, d⟩ := by simpa [Nat.squarefree_iff_prime_squarefree] using s
  have e : p ∣ (p * p).totient := by rw [Nat.totient_mul_of_prime_of_dvd hp dvd_rfl]; exact dvd_mul_right _ _
  have := Nat.dvd_sub ((dvd_mul_right p p).trans d) ((e.trans (Nat.totient_dvd_of_dvd d)).trans (Nat.dvd_of_mod_eq_zero h))
  rw [show n - (n - 1) = 1 by omega] at this
  exact hp.not_dvd_one this
