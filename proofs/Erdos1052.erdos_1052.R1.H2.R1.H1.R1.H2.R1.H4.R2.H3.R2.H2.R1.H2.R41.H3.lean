import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H3_R2_H2_R1_H2_R41

/-!
The unitary divisor sum makes the largest prime divisor divide one plus a prime power.
For an odd prime occurring only once, its successor is twice a positive integer, and both
factors are smaller than the largest prime divisor.
-/

private lemma prime_not_dvd_odd_prime_succ {p r : ℕ} (hp : p.Prime) (hr : r.Prime)
    (hr2 : r ≠ 2) (hle : r ≤ p) : ¬ p ∣ 1 + r := by
  obtain ⟨k, hk⟩ := hr.odd_of_ne_two hr2
  have hr_min := hr.two_le
  intro hd
  have hd' : p ∣ 2 * (k + 1) := by rwa [show 2 * (k + 1) = 1 + r by omega]
  rcases hp.dvd_mul.mp hd' with htwo | hhalf
  · have := Nat.le_of_dvd (by decide : 0 < 2) htwo
    omega
  · have := Nat.le_of_dvd (Nat.succ_pos k) hhalf
    omega

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H3_R2_H2_R1_H2_R41.H3 := by
  intro n p hn hp hmax
  have primeP := Nat.prime_of_mem_primeFactors hp
  have dividesProduct : p ∣ ∏ r ∈ n.primeFactors, (1 + r ^ n.factorization r) := by
    rw [OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn]
    exact dvd_mul_of_dvd_right (Nat.dvd_of_mem_primeFactors hp) 2
  obtain ⟨r, hr, supplies⟩ := (Prime.dvd_finsetProd_iff primeP.prime _).mp dividesProduct
  by_cases hr2 : r = 2
  · subst r
    left
    rwa [← Nat.factorization_def n Nat.prime_two, Nat.add_comm]
  · refine Or.inr ⟨r, hr, hr2, ?_, supplies⟩
    have primeR := Nat.prime_of_mem_primeFactors hr
    have positiveExponent := (primeR.dvd_iff_one_le_factorization hn.2.ne').mp
      (Nat.dvd_of_mem_primeFactors hr)
    by_contra h
    have he : n.factorization r = 1 := by omega
    exact prime_not_dvd_odd_prime_succ primeP primeR hr2 (hmax r hr)
      (by simpa only [he, pow_one] using supplies)
