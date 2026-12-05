import OMAReductions.R_Erdos366_erdos_366_variants_weaker_R4

/-! p divides A*Y, so p^2 divides A^2*Y, and A^3*Y^2 = A^2*Y*(A*Y). Earlier proof by the R4.H1 author. -/

theorem OMA.solution : OMA.R_Erdos366_erdos_366_variants_weaker_R4.H1 := by
  intro A Y hA hY h p hp
  obtain ⟨hp, hd, -⟩ := Nat.mem_primeFactors.mp hp
  have hy := hp.dvd_of_dvd_pow (hd.trans ⟨Y, by ring⟩ : p ∣ (A * Y) ^ 3)
  rw [pow_succ]
  exact (mul_dvd_mul (h p (hp.mem_primeFactors (hy.trans ⟨A, by ring⟩) (by positivity))) hy).trans
    ⟨1, by ring⟩
