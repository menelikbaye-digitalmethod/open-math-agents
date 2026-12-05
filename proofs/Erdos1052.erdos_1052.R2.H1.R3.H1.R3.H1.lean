import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R3_H1_R3
import Mathlib

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H1_R3.H1 := by
  intro n hn _S _h4
  have hge1 : ∀ p ∈ n.primeFactors.erase 2, 1 ≤ (1 + p ^ n.factorization p).factorization 2 := by
    intro p hp
    obtain ⟨hp2, hpmem⟩ := Finset.mem_erase.mp hp
    have hpr : p.Prime := Nat.prime_of_mem_primeFactors hpmem
    obtain ⟨k, hk⟩ := (hpr.odd_of_ne_two hp2).pow (n := n.factorization p)
    have hdvd : 2 ∣ 1 + p ^ n.factorization p := ⟨k + 1, by omega⟩
    exact (Nat.prime_two.dvd_iff_one_le_factorization (by omega)).mp hdvd
  have ha1 : 1 ≤ n.factorization 2 := by
    by_contra hlt
    rcases OMA.R_Erdos1052_erdos_1052_R2.small_two_exponent hn (by omega) with rfl | rfl | rfl
    · have := (Nat.prime_two.dvd_iff_one_le_factorization (by omega)).mp (by omega : 2 ∣ 6); omega
    · have := (Nat.prime_two.dvd_iff_one_le_factorization (by omega)).mp (by omega : 2 ∣ 60); omega
    · have := (Nat.prime_two.dvd_iff_one_le_factorization (by omega)).mp (by omega : 2 ∣ 90); omega
  refine ⟨ha1, ?_, hge1⟩
  obtain ⟨hpos, hsum⟩ := OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_of_isUnitaryPerfect hn
  rw [OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_eq_prod hpos.ne'] at hsum
  have h2mem : 2 ∈ n.primeFactors := by
    rw [← Nat.support_factorization, Finsupp.mem_support_iff]; omega
  rw [← Finset.mul_prod_erase n.primeFactors (fun p => 1 + p ^ n.factorization p) h2mem] at hsum
  have h2a_fac : (1 + 2 ^ n.factorization 2).factorization 2 = 0 := by
    apply Nat.factorization_eq_zero_of_not_dvd
    obtain ⟨k, hk⟩ : ∃ k, n.factorization 2 = k + 1 := ⟨n.factorization 2 - 1, by omega⟩
    rw [hk, pow_succ]; omega
  have hprod_ne : ∏ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun _ _ => by omega
  have hf := congrArg (fun x => x.factorization 2) hsum
  rw [Nat.factorization_mul (by positivity) hprod_ne, Finsupp.add_apply, h2a_fac,
    Nat.factorization_prod (fun _ _ => by omega), Finsupp.finsetSum_apply,
    Nat.factorization_mul (by omega) hpos.ne', Finsupp.add_apply,
    Nat.prime_two.factorization_self] at hf
  omega
