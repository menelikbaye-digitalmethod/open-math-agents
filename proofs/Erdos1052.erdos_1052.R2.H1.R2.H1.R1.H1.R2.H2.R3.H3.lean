import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R1_H1_R2_H2_R3

namespace OMA.S1052bulk

theorem balance {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n := by
  obtain ⟨hpos, hsum⟩ := OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_of_isUnitaryPerfect hn
  rw [← OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_eq_prod hpos.ne']
  exact hsum

theorem even_of_up {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) : 1 ≤ n.factorization 2 := by
  by_contra hcon
  have hpos : 0 < n := hn.2
  have hn0 : n ≠ 0 := hpos.ne'
  have h2n : ¬ 2 ∣ n := by
    intro h
    exact hcon ((Nat.prime_two.dvd_iff_one_le_factorization hn0).mp h)
  have hbal := balance hn
  have hself := OMA.R_Erdos1052_erdos_1052_R2.prod_primeFactors_pow_self hn0
  have hfac : ∀ p ∈ n.primeFactors, 2 ∣ 1 + p ^ n.factorization p := by
    intro p hp
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hp2 : p ≠ 2 := by
      rintro rfl
      exact h2n (Nat.dvd_of_mem_primeFactors hp)
    have hodd : Odd (p ^ n.factorization p) := (hpp.odd_of_ne_two hp2).pow
    have hev : Even (1 + p ^ n.factorization p) := Odd.add_odd odd_one hodd
    exact hev.two_dvd
  have hdvd : 2 ^ n.primeFactors.card ∣ 2 * n := by
    rw [← hbal, ← Finset.prod_const]
    exact Finset.prod_dvd_prod_of_dvd _ _ hfac
  have hcard : n.primeFactors.card ≤ 1 := by
    by_contra hc
    have h4 : 2 ^ 2 ∣ 2 * n := (pow_dvd_pow 2 (by omega)).trans hdvd
    apply h2n
    omega
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hcard with h0 | h1
  · rw [Finset.card_eq_zero] at h0
    rw [h0, Finset.prod_empty] at hbal
    omega
  · obtain ⟨p, hp⟩ := Finset.card_eq_one.mp h1
    have hmem : p ∈ n.primeFactors := by
      rw [hp]
      exact Finset.mem_singleton_self p
    have hpp := Nat.prime_of_mem_primeFactors hmem
    have h2le := hpp.two_le
    have hle := Nat.le_of_dvd hpos (Nat.dvd_of_mem_primeFactors hmem)
    rw [hp, Finset.prod_singleton] at hbal
    rw [hp, Finset.prod_singleton] at hself
    omega

end OMA.S1052bulk

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R1_H1_R2_H2_R3.H3 := by
  intro n hn
  have ha := OMA.S1052bulk.even_of_up hn
  refine ⟨ha, ?_⟩
  have hn0 : n ≠ 0 := hn.2.ne'
  have h2 : 2 ∈ n.primeFactors :=
    Nat.mem_primeFactors.2
      ⟨Nat.prime_two, (Nat.prime_two.dvd_iff_one_le_factorization hn0).2 ha, hn0⟩
  have hd : 1 + 2 ^ n.factorization 2 ∣ 2 * n := by
    rw [← OMA.S1052bulk.balance hn]
    exact Finset.dvd_prod_of_mem (fun p => 1 + p ^ n.factorization p) h2
  have hsplit : 2 ^ n.factorization 2 * (n / 2 ^ n.factorization 2) = n :=
    Nat.ordProj_mul_ordCompl_eq_self n 2
  have hodd : Odd (1 + 2 ^ n.factorization 2) := by
    rw [add_comm]; exact Even.add_one (Nat.even_pow.2 ⟨even_two, by omega⟩)
  have hnd : ¬ 2 ∣ 1 + 2 ^ n.factorization 2 := fun h =>
    (Nat.not_even_iff_odd.2 hodd) (even_iff_two_dvd.2 h)
  have hcop : Nat.Coprime (1 + 2 ^ n.factorization 2) (2 ^ (n.factorization 2 + 1)) :=
    Nat.Coprime.pow_right _ ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).2 hnd).symm
  have hd2 : 1 + 2 ^ n.factorization 2 ∣
      2 ^ (n.factorization 2 + 1) * (n / 2 ^ n.factorization 2) := by
    have h3 : 2 ^ (n.factorization 2 + 1) * (n / 2 ^ n.factorization 2) = 2 * n := by
      rw [pow_succ]
      linarith
    rw [h3]; exact hd
  rw [add_comm]
  exact hcop.dvd_of_dvd_mul_left hd2
