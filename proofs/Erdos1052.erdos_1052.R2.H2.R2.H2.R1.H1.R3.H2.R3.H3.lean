import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H1_R3_H2_R3

open OMA.R_Erdos1052_erdos_1052_R2
open scoped BigOperators

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H1_R3_H2_R3.H3 := by
  intro n hn
  obtain ⟨hnpos, hbal⟩ := sum_udiv_of_isUnitaryPerfect hn
  rw [sum_udiv_eq_prod hnpos.ne'] at hbal
  have h2n : 2 ∣ n := by
    by_contra hn2
    have hpow : 2 ^ n.primeFactors.card ∣ ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) := by
      rw [← Finset.prod_const]
      apply Finset.prod_dvd_prod_of_dvd
      intro p hp
      have hp2 : p ≠ 2 := fun h => hn2 (h ▸ Nat.dvd_of_mem_primeFactors hp)
      have hpo := (Nat.prime_of_mem_primeFactors hp).odd_of_ne_two hp2
      rw [add_comm, ← even_iff_two_dvd]
      exact hpo.pow.add_one
    rw [hbal] at hpow
    have hzero := Nat.factorization_eq_zero_of_not_dvd hn2
    have hcard := (Nat.prime_two.pow_dvd_iff_le_factorization (by omega)).mp hpow
    rw [Nat.factorization_mul two_ne_zero hnpos.ne', Finsupp.add_apply,
      Nat.prime_two.factorization_self, hzero, add_zero] at hcard
    have hn1 : n ≠ 1 := by
      rintro rfl
      simp [Erdos1052.IsUnitaryPerfect, Erdos1052.properUnitaryDivisors] at hn
    have hcardpos := Finset.card_pos.mpr (Nat.nonempty_primeFactors.mpr (by omega : 1 < n))
    obtain ⟨p, hp⟩ := Finset.card_eq_one.mp (show n.primeFactors.card = 1 by omega)
    have hself := prod_primeFactors_pow_self hnpos.ne'
    rw [hp, Finset.prod_singleton] at hbal hself
    omega
  have he := (Nat.prime_two.dvd_iff_one_le_factorization hnpos.ne').mp h2n
  refine ⟨he, ?_⟩
  have hmem := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2n, hnpos.ne'⟩
  have hdiv : 2 ^ n.factorization 2 + 1 ∣ 2 * n := by
    rw [← hbal]
    simpa only [add_comm] using
      (Finset.dvd_prod_of_mem (fun p => 1 + p ^ n.factorization p) hmem)
  have ho : Odd (2 ^ n.factorization 2 + 1) :=
    Even.add_one (Nat.even_pow.mpr ⟨even_two, by omega⟩)
  have hc : Nat.Coprime (2 ^ n.factorization 2 + 1) 2 :=
    (Nat.prime_two.coprime_iff_not_dvd.mpr (fun h =>
      Nat.not_even_iff_odd.mpr ho (even_iff_two_dvd.mpr h))).symm
  have hpart : 2 ^ n.factorization 2 * (n / 2 ^ n.factorization 2) = n :=
    Nat.ordProj_mul_ordCompl_eq_self n 2
  apply (Nat.Coprime.pow_right _ hc).dvd_of_dvd_mul_left
  rw [hpart]
  exact hc.dvd_of_dvd_mul_left hdiv
