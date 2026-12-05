import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R3_H2_R2_H1_R3
import Mathlib

/-!
For a unitary perfect `n` with at least four odd primes of exponent one, write `a = v2(n)`.
* The product formula `∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n` comes from the
  imported reduction `Erdos1052.erdos_1052.R2` (`sum_udiv_of_isUnitaryPerfect`, `sum_udiv_eq_prod`).
* Each odd prime power `p ^ e` makes `1 + p ^ e` even, so `2 ^ (number of odd prime factors)` divides
  `2 * n`, whose 2-adic valuation is `a + 1`. Hence `4 ≤ a + 1`, so `3 ≤ a` and `9 ≤ 2 ^ a + 1`.
  This part adapts Adam Carter's `card_odd_primeFactors_le` (`reductions/Erdos1052.erdos_1052.R1.lean`).
* The factor `1 + 2 ^ a` of the product divides `2 * n`; it is odd, so it divides `n`, and it is
  coprime to `2 ^ a`, so it divides `n / 2 ^ a`.
-/

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H2_R2_H1_R3.H1 := by
  intro n h hP
  obtain ⟨hpos, hs⟩ := OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_of_isUnitaryPerfect h
  have h1 : ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n := by
    rw [← OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_eq_prod hpos.ne']
    exact hs
  -- at most `v2(n) + 1` odd prime factors
  have hev : ∀ p ∈ n.primeFactors.erase 2, 2 ∣ 1 + p ^ n.factorization p := by
    intro p hp
    obtain ⟨hp2, hp1⟩ := Finset.mem_erase.mp hp
    have hpo : Odd p := (Nat.prime_of_mem_primeFactors hp1).odd_of_ne_two hp2
    rw [add_comm, ← even_iff_two_dvd]
    exact (hpo.pow).add_one
  have hdvd : 2 ^ (n.primeFactors.erase 2).card ∣ 2 * n := by
    rw [← h1, ← Finset.prod_const]
    exact (Finset.prod_dvd_prod_of_dvd _ _ hev).trans
      (Finset.prod_dvd_prod_of_subset _ _ _ (Finset.erase_subset _ _))
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hle := (padicValNat_dvd_iff_le (by omega : 2 * n ≠ 0)).mp hdvd
  rw [padicValNat.mul (by norm_num) hpos.ne', padicValNat_self] at hle
  have hsubP : n.primeFactors.filter (fun q => q ≠ 2 ∧ n.factorization q = 1) ⊆
      n.primeFactors.erase 2 := by
    intro q hq
    rw [Finset.mem_filter] at hq
    exact Finset.mem_erase.mpr ⟨hq.2.1, hq.1⟩
  have hcard := Finset.card_le_card hsubP
  have ha3 : 3 ≤ n.factorization 2 := by
    rw [Nat.factorization_def n Nat.prime_two]
    omega
  refine ⟨ha3, ?_, ?_⟩
  · -- the factor `1 + 2 ^ a` of the product divides `2 * n`
    have h2n : 2 ∈ n.primeFactors := by
      rw [Nat.mem_primeFactors]
      refine ⟨Nat.prime_two, ?_, hpos.ne'⟩
      exact Nat.dvd_of_factorization_pos (by omega)
    have hf : 1 + 2 ^ n.factorization 2 ∣ 2 * n := by
      rw [← h1]
      exact Finset.dvd_prod_of_mem _ h2n
    have hodd : Odd (2 ^ n.factorization 2 + 1) :=
      (Nat.even_pow.mpr ⟨even_two, by omega⟩).add_one
    have hcop2 : Nat.Coprime (2 ^ n.factorization 2 + 1) 2 := by
      refine Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr ?_)
      rw [← even_iff_two_dvd]
      exact Nat.not_even_iff_odd.mpr hodd
    have hn : 2 ^ n.factorization 2 + 1 ∣ n := by
      rw [add_comm] at hf
      exact hcop2.dvd_of_dvd_mul_left hf
    have hcop : Nat.Coprime (2 ^ n.factorization 2 + 1) (2 ^ n.factorization 2) :=
      Nat.Coprime.pow_right _ hcop2
    have hmul : 2 ^ n.factorization 2 + 1 ∣
        2 ^ n.factorization 2 * (n / 2 ^ n.factorization 2) := by
      rw [Nat.mul_div_cancel' (Nat.ordProj_dvd n 2)]
      exact hn
    exact hcop.dvd_of_dvd_mul_left hmul
  · have : 2 ^ 3 ≤ 2 ^ n.factorization 2 := Nat.pow_le_pow_right (by norm_num) ha3
    omega

