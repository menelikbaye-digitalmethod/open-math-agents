import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R3_H1_R1_H3_R3

-- Step Erdos1052.erdos_1052.R2.H1.R3.H1.R1.H3.R3.H2: hypothesis H2 of reduction Erdos1052.erdos_1052.R2.H1.R3.H1.R1.H3.R3
-- Credit: @Oceanswave

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H1_R1_H3_R3.H2 := by
  intro n hn
  dsimp only
  set S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
  set R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
  intro ha3 hsumRS hgeR hgeS hR3
  constructor
  · have hSsum : S.card ≤ ∑ p ∈ S, (1 + p).factorization 2 := by
      calc S.card = ∑ _p ∈ S, 1 := by simp
        _ ≤ ∑ p ∈ S, (1 + p).factorization 2 := Finset.sum_le_sum hgeS
    have hRsum : (R.filter (fun q => q % 4 = 3 ∧ Odd (n.factorization q))).card + R.card ≤
        ∑ q ∈ R, (1 + q ^ n.factorization q).factorization 2 := by
      rw [Finset.card_filter, show R.card = ∑ _q ∈ R, 1 by simp, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun q hq => ?_
      split_ifs with h
      · exact hR3 q hq h.1 h.2
      · have := hgeR q hq; omega
    omega
  · obtain ⟨hnpos, hsum⟩ := OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_of_isUnitaryPerfect hn
    have hprod : ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n := by
      rw [← OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_eq_prod hnpos.ne', hsum]
    have hSsub : S ⊆ n.primeFactors := Finset.filter_subset _ _
    have hdvd1 : ∏ p ∈ S, (1 + p) ∣ 2 * n := by
      have heq : ∏ p ∈ S, (1 + p) = ∏ p ∈ S, (1 + p ^ n.factorization p) :=
        Finset.prod_congr rfl fun p hp => by rw [(Finset.mem_filter.mp hp).2.2, pow_one]
      rw [heq, ← hprod]
      exact Finset.prod_dvd_prod_of_subset S n.primeFactors (fun p => 1 + p ^ n.factorization p) hSsub
    have hdvd2 : ∏ p ∈ S, ordCompl[2] (1 + p) ∣ 2 * n :=
      (Finset.prod_dvd_prod_of_dvd _ _ fun p _ => Nat.ordCompl_dvd (1 + p) 2).trans hdvd1
    have h2mem : 2 ∈ n.primeFactors := by
      rw [← Nat.support_factorization, Finsupp.mem_support_iff]
      omega
    have hdisj : Disjoint R S := by
      rw [Finset.disjoint_left]
      intro p hpR hpS
      exact (Finset.mem_filter.mp hpR).2.2 (Finset.mem_filter.mp hpS).2.2
    have hunion : R ∪ S = n.primeFactors.erase 2 := by
      ext p
      simp only [R, S, Finset.mem_union, Finset.mem_filter, Finset.mem_erase]
      tauto
    have hn_fac : 2 * n = 2 ^ (n.factorization 2 + 1) *
        ((∏ q ∈ R, q ^ n.factorization q) * (∏ p ∈ S, p)) := by
      have hself := OMA.R_Erdos1052_erdos_1052_R2.prod_primeFactors_pow_self hnpos.ne'
      rw [← Finset.mul_prod_erase _ _ h2mem, ← hunion, Finset.prod_union hdisj] at hself
      have hSp : ∏ p ∈ S, p ^ n.factorization p = ∏ p ∈ S, p :=
        Finset.prod_congr rfl fun p hp => by rw [(Finset.mem_filter.mp hp).2.2, pow_one]
      rw [hSp] at hself
      calc 2 * n = 2 * (2 ^ n.factorization 2 *
              ((∏ q ∈ R, q ^ n.factorization q) * ∏ p ∈ S, p)) :=
            congrArg (2 * ·) hself.symm
        _ = 2 ^ (n.factorization 2 + 1) *
              ((∏ q ∈ R, q ^ n.factorization q) * ∏ p ∈ S, p) := by
            rw [pow_succ]; ring
    rw [hn_fac] at hdvd2
    have hcop : Nat.Coprime (∏ p ∈ S, ordCompl[2] (1 + p)) (2 ^ (n.factorization 2 + 1)) := by
      refine Nat.Coprime.pow_right _ (Nat.Coprime.prod_left fun p _ => ?_)
      exact (Nat.prime_two.coprime_iff_not_dvd.mpr
        (Nat.not_dvd_ordCompl Nat.prime_two (by positivity))).symm
    exact hcop.dvd_of_dvd_mul_left hdvd2
