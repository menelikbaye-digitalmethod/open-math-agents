import OMAReductions.R_Erdos1052_erdos_1052_R5_H2_R4_H2_R2

open scoped BigOperators

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R5_H2_R4_H2_R2.H1 := by
  intro n hn q hq
  let e := n.factorization q
  have hp := Nat.prime_of_mem_primeFactors hq
  have hqn := Nat.dvd_of_mem_primeFactors hq
  have he := hp.factorization_pos_of_dvd hn.2.ne' hqn
  have hpow : q ^ e ∣ n := Nat.ordProj_dvd n q
  have hnp : ¬ q ∣ 1 + q ^ e := by
    intro h
    have hqe : q ∣ q ^ e := dvd_pow_self q he.ne'
    exact hp.not_dvd_one ((Nat.dvd_add_iff_left hqe).2 h)
  have hbal := OMA.R_Erdos1052_erdos_1052_R5.prod_eq_two_mul hn
  rw [← Finset.mul_prod_erase _ _ hq] at hbal
  have hd : q ^ e ∣ (1 + q ^ e) *
      ∏ p ∈ n.primeFactors.erase q, (1 + p ^ n.factorization p) := by
    rw [hbal]
    exact hpow.trans (dvd_mul_left n 2)
  exact ((hp.coprime_iff_not_dvd.2 hnp).pow_left e).dvd_of_dvd_mul_left hd
