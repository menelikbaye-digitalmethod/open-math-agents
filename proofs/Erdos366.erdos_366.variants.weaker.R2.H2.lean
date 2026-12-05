import OMAReductions.R_Erdos366_erdos_366_variants_weaker_R2

/-! A prime p dividing a^3*b^4*c^5 divides (a*b*c)^5, hence a*b*c, and
(a*b*c)^3 divides a^3*b^4*c^5. Earlier proofs by @Salofe and @sprajs. -/

theorem OMA.solution : OMA.R_Erdos366_erdos_366_variants_weaker_R2.H2 := by
  intro a b c _ _ _ p hp
  obtain ⟨hp, hd, -⟩ := Nat.mem_primeFactors.mp hp
  have h := hp.dvd_of_dvd_pow (hd.trans ⟨a ^ 2 * b, by ring⟩ : p ∣ (a * b * c) ^ 5)
  exact (pow_dvd_pow_of_dvd h 3).trans ⟨b * c ^ 2, by ring⟩
