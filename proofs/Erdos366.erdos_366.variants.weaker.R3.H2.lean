import OMAReductions.R_Erdos366_erdos_366_variants_weaker_R3

/-! Direct prime-divisibility recovery of 3-fullness from 4 * m = D * z ^ 3. -/
-- Credit: @dynamicwebpaige

theorem OMA.solution : OMA.R_Erdos366_erdos_366_variants_weaker_R3.H2 := by
  intro D z m hD _ h4 h32 hodd p hp
  obtain ⟨q, d, _⟩ := Nat.mem_primeFactors.mp hp
  by_cases h2 : p = 2
  · subst h2; rw [← h4] at h32; exact (Nat.mul_dvd_mul_iff_left (by decide : 0 < 4)).mp h32
  · have hz : p ∣ z := (q.dvd_mul.mp (h4 ▸ d.mul_left 4)).elim
      (fun h => hodd p (q.mem_primeFactors h hD.ne') h2) q.dvd_of_dvd_pow
    exact (((Nat.coprime_primes q Nat.prime_two).mpr h2).pow 3 2).dvd_of_dvd_mul_left
      (h4 ▸ (pow_dvd_pow_of_dvd hz 3).mul_left D)
