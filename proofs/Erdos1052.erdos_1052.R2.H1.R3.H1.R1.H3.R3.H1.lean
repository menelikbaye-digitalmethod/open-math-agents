import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R3_H1_R1_H3_R3

-- Step Erdos1052.erdos_1052.R2.H1.R3.H1.R1.H3.R3.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R2.H1.R3.H1.R1.H3.R3
-- Credit: @Oceanswave

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H1_R1_H3_R3.H1 := by
  intro n hn
  dsimp only
  set S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
  set R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
  intro h4
  obtain ⟨hnpos, hsum⟩ := OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_of_isUnitaryPerfect hn
  have hprod : ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n := by
    rw [← OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_eq_prod hnpos.ne', hsum]
  have hgeR : ∀ q ∈ R, 1 ≤ (1 + q ^ n.factorization q).factorization 2 := by
    intro q hq
    have hqpf := (Finset.mem_filter.mp hq).1
    have hq2 := (Finset.mem_filter.mp hq).2.1
    have hqp := Nat.prime_of_mem_primeFactors hqpf
    have hodd : Odd (q ^ n.factorization q) := (hqp.odd_of_ne_two hq2).pow
    have heven : Even (1 + q ^ n.factorization q) := by
      rw [add_comm]
      exact hodd.add_one
    exact (Nat.prime_two.dvd_iff_one_le_factorization (by positivity)).mp (even_iff_two_dvd.mp heven)
  have hgeS : ∀ p ∈ S, 1 ≤ (1 + p).factorization 2 := by
    intro p hp
    have hppf := (Finset.mem_filter.mp hp).1
    have hp2 := (Finset.mem_filter.mp hp).2.1
    have hpp := Nat.prime_of_mem_primeFactors hppf
    have heven : Even (1 + p) := by
      rw [add_comm]
      exact (hpp.odd_of_ne_two hp2).add_one
    exact (Nat.prime_two.dvd_iff_one_le_factorization (by positivity)).mp (even_iff_two_dvd.mp heven)
  have hR3 : ∀ q ∈ R, q % 4 = 3 → Odd (n.factorization q) →
      2 ≤ (1 + q ^ n.factorization q).factorization 2 := by
    intro q _ hq4 ⟨k, hk⟩
    have hpow4 : ∀ m : ℕ, q ^ (2 * m + 1) % 4 = 3 := by
      intro m
      induction m with
      | zero => simpa using hq4
      | succ m ih =>
        have hstep : q ^ (2 * (m + 1) + 1) = q ^ (2 * m + 1) * (q * q) := by ring
        rw [hstep, Nat.mul_mod, ih, Nat.mul_mod q q 4, hq4]
    have hmod : (1 + q ^ n.factorization q) % 4 = 0 := by
      rw [hk, Nat.add_mod, hpow4 k]
    have hdvd : 2 ^ 2 ∣ 1 + q ^ n.factorization q := by
      exact Nat.dvd_of_mod_eq_zero hmod
    exact (Nat.prime_two.pow_dvd_iff_le_factorization (by positivity)).mp hdvd
  have hfac_eq : ∑ p ∈ n.primeFactors, (1 + p ^ n.factorization p).factorization 2 =
      n.factorization 2 + 1 := by
    have h := congrArg (fun x : ℕ => x.factorization 2) hprod
    rw [Nat.factorization_prod (fun p _ => by positivity), Finsupp.finsetSum_apply,
      Nat.factorization_mul (by norm_num) hnpos.ne', Finsupp.add_apply,
      Nat.Prime.factorization_self Nat.prime_two] at h
    omega
  have hSsub : S ⊆ n.primeFactors := Finset.filter_subset _ _
  have hSsum_ge : S.card ≤ ∑ p ∈ S, (1 + p ^ n.factorization p).factorization 2 := by
    calc S.card = ∑ _p ∈ S, 1 := by simp
      _ ≤ ∑ p ∈ S, (1 + p ^ n.factorization p).factorization 2 := by
        refine Finset.sum_le_sum fun p hp => ?_
        rw [(Finset.mem_filter.mp hp).2.2, pow_one]
        exact hgeS p hp
  have hS_le_all : ∑ p ∈ S, (1 + p ^ n.factorization p).factorization 2 ≤
      ∑ p ∈ n.primeFactors, (1 + p ^ n.factorization p).factorization 2 :=
    Finset.sum_le_sum_of_subset hSsub
  have ha3 : 3 ≤ n.factorization 2 := by omega
  have h2mem : 2 ∈ n.primeFactors := by
    rw [← Nat.support_factorization, Finsupp.mem_support_iff]
    omega
  have h2zero : (1 + 2 ^ n.factorization 2).factorization 2 = 0 := by
    apply Nat.factorization_eq_zero_of_not_dvd
    intro hdvd
    have hpow : 2 ∣ 2 ^ n.factorization 2 := dvd_pow_self 2 (by omega)
    have h1 : 2 ∣ 1 := (Nat.dvd_add_iff_left hpow).mpr hdvd
    omega
  have hdisj : Disjoint R S := by
    rw [Finset.disjoint_left]
    intro p hpR hpS
    exact (Finset.mem_filter.mp hpR).2.2 (Finset.mem_filter.mp hpS).2.2
  have hunion : R ∪ S = n.primeFactors.erase 2 := by
    ext p
    simp only [R, S, Finset.mem_union, Finset.mem_filter, Finset.mem_erase]
    tauto
  have hsumRS : n.factorization 2 + 1 =
      (∑ q ∈ R, (1 + q ^ n.factorization q).factorization 2) +
      (∑ p ∈ S, (1 + p).factorization 2) := by
    rw [← hfac_eq, ← Finset.add_sum_erase _ _ h2mem, h2zero, zero_add, ← hunion,
      Finset.sum_union hdisj]
    congr 1
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [(Finset.mem_filter.mp hp).2.2, pow_one]
  exact ⟨ha3, hsumRS, hgeR, hgeS, hR3⟩
