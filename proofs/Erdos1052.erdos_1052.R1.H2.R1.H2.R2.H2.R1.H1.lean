import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R2_H2_R1

-- Shorter proof (the first solve keeps its credit).
-- (1+p)(1+q) divides prod (1 + p^a_p) = 2n, so r^2 | 2n, hence r^2 | n for odd r, contradicting exponent 1.

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R2_H2_R1.H1 := by
  intro n hn p hp q hq hpq fp fq r hr hr2 hr1 h1 h2
  have h := OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn
  have := Finset.prod_dvd_prod_of_subset {p, q} n.primeFactors (fun x => 1 + x ^ n.factorization x) (by simp [Finset.insert_subset_iff, hp, hq])
  rw [Finset.prod_pair hpq, h, fp, fq, pow_one, pow_one] at this
  have P := Nat.prime_of_mem_primeFactors hr
  have c := (Nat.coprime_primes P Nat.prime_two).2 hr2
  have := (P.pow_dvd_iff_le_factorization hn.2.ne').1 (by rw [sq]; exact (c.mul_left c).dvd_of_dvd_mul_left ((mul_dvd_mul h1 h2).trans this))
  omega
