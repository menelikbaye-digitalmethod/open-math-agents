import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R2_H1_R1_H1_R3_H2_R1

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R2.H1.R1.H1.R3.H2.R1.H2: hypothesis H2 of reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R2.H1.R1.H1.R3.H2.R1
-- Credit: @benjorgensen02-glitch
-- The product formula prod (1 + p ^ e) = 2 * n is the theorem prod_eq_two_mul from the merged
-- reduction Erdos1052.erdos_1052.R1 by @adammcarter, used here through the imports.
--
-- Idea: a non squarefree odd part gives a repeated odd prime p. If p were the only odd prime, the
-- product formula would read (1 + A) * (1 + B) = 2 * A * B with A the power of 2 (at least 2) and
-- B = p ^ e (at least 9), which is impossible.

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R2_H1_R1_H1_R3_H2_R1.H2 := by
  intro n hn hv hsq S hS
  have hn0 : n ≠ 0 := by
    have := hn.2
    omega
  have hfd : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
  have ha0 : n.factorization 2 ≠ 0 := by omega
  have h2mem : 2 ∈ n.primeFactors := by
    rw [← Nat.support_factorization]
    exact Finsupp.mem_support_iff.mpr ha0
  have hdecomp : 2 ^ padicValNat 2 n * (n / 2 ^ padicValNat 2 n) = n := by
    rw [← hfd]
    exact Nat.ordProj_mul_ordCompl_eq_self n 2
  have hodd : ¬ 2 ∣ n / 2 ^ padicValNat 2 n := by
    rw [← hfd]
    exact Nat.not_dvd_ordCompl Nat.prime_two hn0
  have hex : ∃ p, p.Prime ∧ p * p ∣ n / 2 ^ padicValNat 2 n := by
    by_contra h
    apply hsq
    rw [Nat.squarefree_iff_prime_squarefree]
    intro x hx hd
    exact h ⟨x, hx, hd⟩
  obtain ⟨p, hp, hpp⟩ := hex
  have hp2 : p ≠ 2 := by
    intro h
    apply hodd
    rw [h] at hpp
    exact (dvd_mul_right 2 2).trans hpp
  have hpn : p ^ 2 ∣ n := by
    rw [pow_two]
    exact hpp.trans (Nat.div_dvd_of_dvd ⟨_, hdecomp.symm⟩)
  have hpS : p ∈ S := (hS p).mpr ⟨hp, hp2, hpn⟩
  have hpmem : p ∈ n.primeFactors.erase 2 :=
    Finset.mem_erase.mpr ⟨hp2, Nat.mem_primeFactors.mpr
      ⟨hp, (dvd_pow_self p two_ne_zero).trans hpn, hn0⟩⟩
  have hself : ∏ q ∈ n.primeFactors, q ^ n.factorization q = n := by
    conv_rhs => rw [← Nat.prod_factorization_pow_eq_self hn0]
    rw [Finsupp.prod, Nat.support_factorization]
  rw [← Finset.mul_prod_erase n.primeFactors (fun q => q ^ n.factorization q) h2mem] at hself
  have hodd_prod : n / 2 ^ padicValNat 2 n =
      ∏ q ∈ n.primeFactors.erase 2, q ^ n.factorization q := by
    rw [← hfd]
    apply Nat.div_eq_of_eq_mul_right (pow_pos (by norm_num) _)
    exact hself.symm
  refine ⟨⟨p, hpS⟩, ?_, hodd_prod⟩
  by_contra hcard
  have hsingle : n.primeFactors.erase 2 = {p} := by
    symm
    apply Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr hpmem)
    rw [Finset.card_singleton]
    omega
  have hprod := OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn
  rw [← Finset.mul_prod_erase n.primeFactors (fun q => 1 + q ^ n.factorization q) h2mem,
    hsingle, Finset.prod_singleton] at hprod
  rw [hsingle, Finset.prod_singleton] at hself
  have hA : 2 ≤ 2 ^ n.factorization 2 := by
    calc 2 = 2 ^ 1 := (pow_one 2).symm
      _ ≤ 2 ^ n.factorization 2 := Nat.pow_le_pow_right (by norm_num) (by omega)
  have he : 2 ≤ n.factorization p := (hp.pow_dvd_iff_le_factorization hn0).mp hpn
  have hp3 : 3 ≤ p := by
    have := hp.two_le
    omega
  have hB : 9 ≤ p ^ n.factorization p := by
    calc 9 = 3 ^ 2 := by norm_num
      _ ≤ p ^ 2 := Nat.pow_le_pow_left hp3 2
      _ ≤ p ^ n.factorization p := Nat.pow_le_pow_right (by omega) he
  generalize 2 ^ n.factorization 2 = A at hprod hself hA
  generalize p ^ n.factorization p = B at hprod hself hB
  rw [← hself] at hprod
  have h1 : 2 * B ≤ A * B := Nat.mul_le_mul_right B hA
  have h2 : A * 9 ≤ A * B := Nat.mul_le_mul_left A hB
  have h3 : 1 + B + A + A * B = 2 * (A * B) := by
    rw [← hprod]
    ring
  omega
