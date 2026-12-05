import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H2_R41

/-!
The least odd prime divisor of a unitary perfect number is a Mersenne prime
if it occurs with exponent one. An odd prime dividing its successor would
divide both the original number and half the successor.
-/

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1 (dvd_two_mul_of_src)

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H2_R41.H2 := by
  intro n p hn hp hp_ne_two hmin hexp
  have hp_prime := Nat.prime_of_mem_primeFactors hp
  have hp_lower := hp_prime.two_le
  obtain ⟨k, hk⟩ := hp_prime.odd_of_ne_two hp_ne_two
  have hhalf : p + 1 = 2 * (k + 1) := by omega
  refine ⟨(p + 1).primeFactorsList.length, Nat.eq_prime_pow_of_unique_prime_dvd (by omega) ?_⟩
  intro q hq hdiv
  by_contra hq_ne_two
  have hnot : ¬ q ∣ 2 := fun h => hq_ne_two ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h)
  have htotal : q ∣ 2 * n := dvd_two_mul_of_src hn hp (by simpa [hexp, Nat.add_comm] using hdiv)
  have hqn := (hq.dvd_mul.mp htotal).resolve_left hnot
  have hlower := hmin q (Nat.mem_primeFactors.mpr ⟨hq, hqn, hn.2.ne'⟩) hq_ne_two
  rw [hhalf] at hdiv
  have hupper := Nat.le_of_dvd (Nat.succ_pos k) ((hq.dvd_mul.mp hdiv).resolve_left hnot)
  omega

