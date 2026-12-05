import OMAReductions.R_oeis_a139804_R1
theorem OMA.solution : OMA.R_oeis_a139804_R1.H1 := by
  rintro n m ⟨h0, hp⟩ h1
  have g (q) (hq : q.Prime) (d : q ∣ m) : 3 ^ n < q := by
    by_contra! h
    have := (Nat.dvd_prime hp).1 ((Nat.dvd_factorial hq.pos h).add d)
    have := Nat.self_le_factorial (3 ^ n)
    have := hq.two_le
    omega
  exact ⟨g, or_iff_not_imp_left.2 fun h => (Nat.pow_le_pow_left (g _ (Nat.minFac_prime h1) m.minFac_dvd) 2).trans (Nat.minFac_sq_le_self (by omega) h)⟩
