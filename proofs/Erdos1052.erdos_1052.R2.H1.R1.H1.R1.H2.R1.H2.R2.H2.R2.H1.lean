import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R1_H2_R1_H2_R2_H2_R2

namespace OMA.S1052gcd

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

theorem not_dvd_seed {q k : ℕ} (hq : q.Prime) (hq3 : q ≠ 3) : ¬ q ∣ 2 ^ (q ^ k) + 1 := by
  intro h
  haveI : Fact q.Prime := ⟨hq⟩
  have h1 : ((2 ^ (q ^ k) + 1 : ℕ) : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr h
  push_cast at h1
  rw [ZMod.pow_card_pow] at h1
  have h3 : ((3 : ℕ) : ZMod q) = 0 := by
    push_cast
    rw [← h1]
    norm_num
  have hd : q ∣ 3 := (ZMod.natCast_eq_zero_iff _ _).mp h3
  exact hq3 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).mp hd)

end OMA.S1052gcd

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R1_H2_R1_H2_R2_H2_R2.H1 := by
  intro n hn hcase
  have ha1 := OMA.S1052gcd.even_of_up hn
  apply Nat.le_of_eq
  rcases hcase with hle | hpp
  · have ha : n.factorization 2 = 1 := by omega
    rw [ha]
    simp
  · obtain ⟨q, k, hq, hk, hqk⟩ := (isPrimePow_nat_iff _).mp hpp
    rw [← hqk]
    by_cases hq3 : q = 3
    · subst hq3
      have hc : 3 ^ k / 3 ^ (3 ^ k).factorization 3 = 1 := by
        rw [Nat.prime_three.factorization_pow, Finsupp.single_eq_same]
        exact Nat.div_self (by positivity)
      rw [hc]
      exact Nat.gcd_one_left _
    · have h3 : ¬ 3 ∣ q ^ k := fun h =>
        hq3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hq).mp
          (Nat.prime_three.dvd_of_dvd_pow h)).symm
      have hc : q ^ k / 3 ^ (q ^ k).factorization 3 = q ^ k := by
        rw [Nat.factorization_eq_zero_of_not_dvd h3, pow_zero, Nat.div_one]
      rw [hc]
      exact Nat.Coprime.pow_left k
        ((Nat.Prime.coprime_iff_not_dvd hq).mpr (OMA.S1052gcd.not_dvd_seed hq hq3))
