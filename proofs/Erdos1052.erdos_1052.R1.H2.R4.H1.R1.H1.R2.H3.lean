import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R4_H1_R1_H1_R2

-- Step Erdos1052.erdos_1052.R1.H2.R4.H1.R1.H1.R2.H3: hypothesis H3 of reduction Erdos1052.erdos_1052.R1.H2.R4.H1.R1.H1.R2
-- Credit: @josusanmartin
-- Two distinct primes of the level share the odd prime label q, so q divides both factors 1 + p of the unitary divisor product 2 n, giving q ^ 2 dividing n.

-- The first three helper lemmas (the unitary divisor sum as a product over prime powers) are adapted from
-- proofs/Erdos1052.erdos_1052.R2.H1.R3.H2.R2.H2.R3.H3.R1.H1.lean in this repository.
lemma oma_ppe (n : ℕ) (hn : n ≠ 0) : ∏ p ∈ n.primeFactors, p ^ n.factorization p = n := by
  rw [← Nat.support_factorization]
  first
    | exact Nat.factorization_prod_pow_eq_self hn
    | exact Nat.prod_factorization_pow_eq_self hn

lemma oma_g_pf (e : ℕ → ℕ) : ∀ T : Finset ℕ, (∀ p ∈ T, p.Prime) → (∀ p ∈ T, e p ≠ 0) →
    (∏ p ∈ T, p ^ e p).primeFactors = T := by
  intro T
  induction T using Finset.induction_on with
  | empty => intro _ _; simp
  | @insert a T ha ih =>
    intro hT he
    have hap : a.Prime := hT a (Finset.mem_insert_self a T)
    have hT' : ∀ p ∈ T, p.Prime := fun p hp => hT p (Finset.mem_insert_of_mem hp)
    have he' : ∀ p ∈ T, e p ≠ 0 := fun p hp => he p (Finset.mem_insert_of_mem hp)
    rw [Finset.prod_insert ha, Nat.primeFactors_mul (pow_ne_zero _ hap.ne_zero)
      (Finset.prod_ne_zero_iff.mpr fun p hp => pow_ne_zero _ (hT' p hp).ne_zero),
      Nat.primeFactors_pow _ (he a (Finset.mem_insert_self a T)), hap.primeFactors, ih hT' he']
    exact (Finset.insert_eq a T).symm

lemma oma_usum (n : ℕ) (hn : 0 < n) :
    ∑ d ∈ Erdos1052.properUnitaryDivisors n, d + n =
      ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) := by
  classical
  have hn0 : n ≠ 0 := hn.ne'
  have hPp : ∀ p ∈ n.primeFactors, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors hp
  have hPe : ∀ p ∈ n.primeFactors, n.factorization p ≠ 0 := fun p hp => by
    have h := Nat.mem_primeFactors.mp hp
    exact (h.1.factorization_pos_of_dvd h.2.2 h.2.1).ne'
  have hU : ∑ d ∈ Erdos1052.properUnitaryDivisors n, d + n =
      ∑ d ∈ (Finset.Icc 1 n).filter (fun d => d ∣ n ∧ d.Coprime (n / d)), d := by
    have hins : (Finset.Icc 1 n).filter (fun d => d ∣ n ∧ d.Coprime (n / d)) =
        insert n (Erdos1052.properUnitaryDivisors n) := by
      unfold Erdos1052.properUnitaryDivisors
      rw [← Finset.Ico_insert_right hn, Finset.filter_insert,
        if_pos ⟨dvd_rfl, by rw [Nat.div_self hn]; exact Nat.coprime_one_right n⟩]
    rw [hins, Finset.sum_insert (by simp [Erdos1052.properUnitaryDivisors]), add_comm]
  have key : ∑ T ∈ n.primeFactors.powerset, ∏ p ∈ T, p ^ n.factorization p =
      ∑ d ∈ (Finset.Icc 1 n).filter (fun d => d ∣ n ∧ d.Coprime (n / d)), d := by
    refine Finset.sum_nbij' (fun T => ∏ p ∈ T, p ^ n.factorization p) (fun d => d.primeFactors)
      ?_ ?_ ?_ ?_ ?_
    · intro T hT
      try simp only [Finset.mem_coe] at hT ⊢
      have hT' : T ⊆ n.primeFactors := Finset.mem_powerset.mp hT
      have hsd := Finset.prod_sdiff (f := fun p => p ^ n.factorization p) hT'
      rw [oma_ppe n hn0] at hsd
      have hapos : 0 < ∏ p ∈ T, p ^ n.factorization p :=
        Finset.prod_pos fun p hp => pow_pos (hPp p (hT' hp)).pos _
      have hdvd : (∏ p ∈ T, p ^ n.factorization p) ∣ n := Dvd.intro_left _ hsd
      have hdiv : n / ∏ p ∈ T, p ^ n.factorization p =
          ∏ p ∈ n.primeFactors \ T, p ^ n.factorization p :=
        Nat.div_eq_of_eq_mul_left hapos hsd.symm
      refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hapos, Nat.le_of_dvd hn hdvd⟩, hdvd, ?_⟩
      rw [hdiv]
      refine Nat.Coprime.prod_left fun p hp => Nat.Coprime.prod_right fun q hq => ?_
      have hq' := Finset.mem_sdiff.mp hq
      exact Nat.coprime_pow_primes _ _ (hPp p (hT' hp)) (hPp q hq'.1)
        (fun h => hq'.2 (h ▸ hp))
    · intro d hd
      try simp only [Finset.mem_coe] at hd ⊢
      have hd' := Finset.mem_filter.mp hd
      exact Finset.mem_powerset.mpr (Nat.primeFactors_mono hd'.2.1 hn0)
    · intro T hT
      try simp only [Finset.mem_coe] at hT
      have hT' : T ⊆ n.primeFactors := Finset.mem_powerset.mp hT
      exact oma_g_pf n.factorization T (fun p hp => hPp p (hT' hp)) (fun p hp => hPe p (hT' hp))
    · intro d hd
      try simp only [Finset.mem_coe] at hd
      obtain ⟨hd1, hdn, hcop⟩ := Finset.mem_filter.mp hd
      have hd1' := (Finset.mem_Icc.mp hd1).1
      have hd0 : d ≠ 0 := by omega
      have hq0 : n / d ≠ 0 := (Nat.div_pos (Nat.le_of_dvd hn hdn) (by omega)).ne'
      have hnd : n = d * (n / d) := (Nat.mul_div_cancel' hdn).symm
      have hfe : ∀ p ∈ d.primeFactors, n.factorization p = d.factorization p := by
        intro p hp
        have hpd : p ∣ d := Nat.dvd_of_mem_primeFactors hp
        have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
        have hnot : ¬ p ∣ n / d := by
          intro h
          have h1 := Nat.dvd_gcd hpd h
          rw [Nat.Coprime.gcd_eq_one hcop] at h1
          exact hpp.one_lt.ne' (Nat.dvd_one.mp h1)
        conv_lhs => rw [hnd]
        rw [Nat.factorization_mul hd0 hq0, Finsupp.add_apply,
          Nat.factorization_eq_zero_of_not_dvd hnot, add_zero]
      calc ∏ p ∈ d.primeFactors, p ^ n.factorization p
          = ∏ p ∈ d.primeFactors, p ^ d.factorization p :=
            Finset.prod_congr rfl (fun p hp => by rw [hfe p hp])
        _ = d := oma_ppe d hd0
    · intro T _
      rfl
  rw [hU, ← key, Finset.prod_one_add]

lemma oma_prod_eq (n : ℕ) (hn : Erdos1052.IsUnitaryPerfect n) :
    ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n := by
  rw [← oma_usum n hn.2, hn.1]
  ring


lemma oma_label (k q p : ℕ) (h3 : (1 + p).factorization 2 = k)
    (h4 : ((1 + p) / 2 ^ k).minFac = q) :
    (q = 1 ∧ 1 + p = 2 ^ k) ∨ (q.Prime ∧ q ≠ 2 ∧ q ∣ 1 + p) := by
  subst h3
  have hm := Nat.ordProj_mul_ordCompl_eq_self (1 + p) 2
  have hodd := Nat.not_dvd_ordCompl Nat.prime_two (show 1 + p ≠ 0 by omega)
  by_cases h1 : (1 + p) / 2 ^ (1 + p).factorization 2 = 1
  · left
    rw [h1, Nat.minFac_one] at h4
    rw [h1, mul_one] at hm
    exact ⟨h4.symm, hm.symm⟩
  · right
    have hq := Nat.minFac_prime h1
    rw [h4] at hq
    refine ⟨hq, ?_, ?_⟩
    · intro h2
      apply hodd
      have := Nat.minFac_dvd ((1 + p) / 2 ^ (1 + p).factorization 2)
      rw [h4, h2] at this
      exact this
    · have := Nat.minFac_dvd ((1 + p) / 2 ^ (1 + p).factorization 2)
      rw [h4] at this
      exact this.trans (Dvd.intro_left _ hm)

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R4_H1_R1_H1_R2.H3 := by
  intro n k q hn S hcard
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp hcard
  obtain ⟨haS, haq⟩ := Finset.mem_filter.mp ha
  obtain ⟨hbS, hbq⟩ := Finset.mem_filter.mp hb
  obtain ⟨ha1, hak⟩ := Finset.mem_filter.mp haS
  obtain ⟨hb1, hbk⟩ := Finset.mem_filter.mp hbS
  obtain ⟨hapf, ha2, hae⟩ := Finset.mem_filter.mp ha1
  obtain ⟨hbpf, hb2, hbe⟩ := Finset.mem_filter.mp hb1
  have hn0 : n ≠ 0 := hn.2.ne'
  have hq : q.Prime ∧ q ≠ 2 ∧ q ∣ 1 + a ∧ q ∣ 1 + b := by
    rcases oma_label k q a hak haq with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩ <;>
      rcases oma_label k q b hbk hbq with ⟨h4, h5⟩ | ⟨h4, h5, h6⟩
    · exact absurd (by omega : a = b) hab
    · exact absurd h4 (by rw [h1]; exact Nat.not_prime_one)
    · exact absurd h1 (by rw [h4]; exact Nat.not_prime_one)
    · exact ⟨h1, h2, h3, h6⟩
  obtain ⟨hqp, hq2, hqa, hqb⟩ := hq
  have hprod := oma_prod_eq n hn
  have hsub : ({a, b} : Finset ℕ) ⊆ n.primeFactors := by
    intro x hx
    rcases Finset.mem_insert.mp hx with h | h
    · rw [h]; exact hapf
    · rw [Finset.mem_singleton.mp h]; exact hbpf
  have hdvd := Finset.prod_dvd_prod_of_subset _ _ (fun p => 1 + p ^ n.factorization p) hsub
  rw [Finset.prod_pair hab, hprod, hae, hbe, pow_one, pow_one] at hdvd
  have hq2d : q ^ 2 ∣ 2 * n := by
    rw [sq]
    exact (Nat.mul_dvd_mul hqa hqb).trans hdvd
  have hcop : Nat.Coprime (q ^ 2) 2 :=
    Nat.Coprime.pow_left 2 ((Nat.coprime_primes hqp Nat.prime_two).mpr hq2)
  have hqn : q ^ 2 ∣ n := hcop.dvd_of_dvd_mul_right (by rw [mul_comm] at hq2d; exact hq2d)
  exact (hqp.pow_dvd_iff_le_factorization hn0).mp hqn
