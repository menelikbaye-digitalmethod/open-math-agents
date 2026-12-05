import OMAReductions.R_Erdos396_erdos_396_R3

-- Shorter proof of the existing Kummer carry criterion; original proof credited to its authors.
theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3.H1 := by
  intro k n hk h
  have hn : ∀ i ∈ Finset.range (k+1), n-i ≠ 0 := by
    intro i hi
    have := Finset.mem_range.mp hi
    omega
  rw [Nat.descFactorial_eq_prod_range, Nat.centralBinom_eq_two_mul_choose, two_mul,
    ← Nat.factorization_prime_le_iff_dvd (Finset.prod_ne_zero_iff.mpr hn)
      (Nat.choose_pos (by omega)).ne']
  intro p hp
  rw [Nat.factorization_prod hn, Finsupp.finsetSum_apply,
    Nat.factorization_choose' (b := 2*n+1) hp (by have := Nat.log_le_self p (n+n); omega)]
  simpa only [Nat.factorization_def _ hp, two_mul] using h p hp
