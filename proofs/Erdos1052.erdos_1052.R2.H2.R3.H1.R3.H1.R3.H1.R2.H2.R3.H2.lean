import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R3_H1_R3_H1_R2_H2_R3

lemma two_pow_mul_odd_fac_two (a c : ℕ) (hc : Odd c) :
    (2 ^ a * c).factorization 2 = a := by
  have hc0 : c ≠ 0 := hc.pos.ne'
  have hnd : ¬ 2 ∣ c := hc.not_two_dvd_nat
  rw [Nat.factorization_mul (pow_ne_zero a two_ne_zero) hc0, Finsupp.add_apply,
    Nat.factorization_pow, Nat.factorization_eq_zero_of_not_dvd hnd]
  simp [Nat.prime_two.factorization_self]

lemma two_pow_add_one_coprime (a k : ℕ) (ha : 0 < a) : Nat.Coprime (2 ^ a + 1) (2 ^ k) := by
  apply Nat.Coprime.pow_right
  rw [Nat.coprime_two_right]
  exact (Nat.even_pow.mpr ⟨even_two, ha.ne'⟩).add_one

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R3_H1_R3_H1_R2_H2_R3.H2 := by
  intro c a S hc ha _ heq
  have hn0 : 2 ^ a * c ≠ 0 := mul_ne_zero (pow_ne_zero a two_ne_zero) hc.pos.ne'
  have hmem : 2 ∈ (2 ^ a * c).primeFactors := by
    rw [Nat.mem_primeFactors]
    refine ⟨Nat.prime_two, ?_, hn0⟩
    exact Dvd.dvd.mul_right (dvd_pow_self 2 (by omega)) c
  have h1 : 1 + 2 ^ a ∣ ∏ p ∈ (2 ^ a * c).primeFactors, (1 + p ^ (2 ^ a * c).factorization p) := by
    have := Finset.dvd_prod_of_mem (fun p => 1 + p ^ (2 ^ a * c).factorization p) hmem
    simpa only [two_pow_mul_odd_fac_two a c hc] using this
  have h2 : 2 ^ a + 1 ∣ 2 ^ (a + 1) * (c * ∏ p ∈ S, p) := by
    have e : 2 ^ (a + 1) * (c * ∏ p ∈ S, p) = (2 * (2 ^ a * c)) * (∏ p ∈ S, p) := by ring
    rw [e, ← heq, Nat.add_comm]
    exact Dvd.dvd.mul_right h1 _
  exact (two_pow_add_one_coprime a (a + 1) (by omega)).dvd_of_dvd_mul_left h2
