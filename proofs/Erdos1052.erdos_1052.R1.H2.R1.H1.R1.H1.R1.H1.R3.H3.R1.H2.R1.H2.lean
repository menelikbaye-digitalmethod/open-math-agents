import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R3_H3_R1_H2_R1

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R3.H3.R1.H2.R1.H2: a prime divisor of 2 ^ a + 1 is odd, not 3 (a even), divides n by the product formula, and is simple since only 3 has a square

namespace OMA.P_Erdos1052_seedprimes

theorem step : ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    Even (padicValNat 2 n) → 0 < padicValNat 2 n →
    ∀ q : ℕ, q.Prime → q ∣ 2 ^ padicValNat 2 n + 1 →
      q ∣ n ∧ 3 < q ∧ n.factorization q = 1 := by
  intro n hn h3 hev hpos q hq hdvd
  have hprod := OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn
  have hn0 : n ≠ 0 := hn.2.ne'
  have hfac : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
  have h2n : 2 ∣ n := by
    by_contra h
    have h0 := padicValNat.eq_zero_of_not_dvd h
    omega
  have hmem : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2n, hn0⟩
  have hd : 1 + 2 ^ n.factorization 2 ∣ 2 * n := by
    rw [← hprod]
    exact Finset.dvd_prod_of_mem (fun p => 1 + p ^ n.factorization p) hmem
  rw [hfac, add_comm] at hd
  obtain ⟨a, ha⟩ : ∃ a, a = padicValNat 2 n := ⟨_, rfl⟩
  rw [← ha] at hev hpos hdvd hd
  have hq2 : q ≠ 2 := by
    rintro rfl
    have h4 : 2 ∣ 2 ^ a := dvd_pow_self 2 (by omega)
    omega
  have hq3 : q ≠ 3 := by
    rintro rfl
    obtain ⟨k, hk⟩ := hev
    have h4 : 2 ^ a % 3 = 1 := by
      rw [hk, ← two_mul, pow_mul, Nat.pow_mod]
      norm_num
    omega
  have hqn : q ∣ n :=
    Nat.Coprime.dvd_of_dvd_mul_left ((Nat.coprime_primes hq Nat.prime_two).2 hq2) (hdvd.trans hd)
  have hq5 : 3 < q := by
    have h2 := hq.two_le
    omega
  refine ⟨hqn, hq5, ?_⟩
  have hp1 : 0 < n.factorization q := hq.factorization_pos_of_dvd hn0 hqn
  by_contra hne1
  have h4 : q ^ 2 ∣ n := (hq.pow_dvd_iff_le_factorization hn0).mpr (by omega)
  exact hq3 ((h3 q).mp ⟨hq, hq2, h4⟩)

end OMA.P_Erdos1052_seedprimes

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R3_H3_R1_H2_R1.H2 :=
  OMA.P_Erdos1052_seedprimes.step
