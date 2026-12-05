import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R6_H1_R1_H2_R2

theorem OMAval_L1 (S : Finset ℕ) (q : ℕ) (hq : q.Prime) (h0 : ∏ p ∈ S, (1 + p) ≠ 0) :
    (S.filter (fun p => q ∣ p + 1)).card ≤ (∏ p ∈ S, (1 + p)).factorization q := by
  have h1 : q ^ (S.filter (fun p => q ∣ p + 1)).card ∣
      ∏ p ∈ S.filter (fun p => q ∣ p + 1), (1 + p) := by
    rw [← Finset.prod_const]
    apply Finset.prod_dvd_prod_of_dvd
    intro p hp
    rw [add_comm]
    exact (Finset.mem_filter.mp hp).2
  have h2 : ∏ p ∈ S.filter (fun p => q ∣ p + 1), (1 + p) ∣ ∏ p ∈ S, (1 + p) :=
    Finset.prod_dvd_prod_of_subset _ _ _ (Finset.filter_subset _ _)
  exact (hq.pow_dvd_iff_le_factorization h0).mp (h1.trans h2)

theorem OMAval_A (a c u : ℕ) (S : Finset ℕ) (hc : Odd c)
    (hS : ∀ p ∈ S, p.Prime ∧ ¬ p ∣ 2 ^ a * c)
    (heq : u * (∏ p ∈ S, (1 + p)) = 2 * (2 ^ a * c) * ∏ p ∈ S, p)
    (q : ℕ) (hq : q.Prime) (hq2 : q ≠ 2) :
    (S.filter (fun p => q ∣ p + 1)).card ≤ c.factorization q + 1 := by
  have hc0 : c ≠ 0 := by
    rcases hc with ⟨k, hk⟩
    omega
  have hprod0 : ∏ p ∈ S, p ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun p hp => (hS p hp).1.ne_zero)
  have h2c : 2 ^ a * c ≠ 0 := mul_ne_zero (pow_ne_zero _ two_ne_zero) hc0
  have hN0 : 2 * (2 ^ a * c) * ∏ p ∈ S, p ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero h2c) hprod0
  have hu0 : u ≠ 0 := by
    rintro rfl
    rw [zero_mul] at heq
    exact hN0 heq.symm
  have hP0 : ∏ p ∈ S, (1 + p) ≠ 0 := by
    intro h
    rw [h, mul_zero] at heq
    exact hN0 heq.symm
  have h1 := OMAval_L1 S q hq hP0
  have h3 : (∏ p ∈ S, (1 + p)).factorization q ≤
      (2 * (2 ^ a * c) * ∏ p ∈ S, p).factorization q := by
    rw [← heq, Nat.factorization_mul hu0 hP0, Finsupp.add_apply]
    exact Nat.le_add_left _ _
  have hq2' : (2 : ℕ).factorization q = 0 :=
    Nat.factorization_eq_zero_of_not_dvd
      (fun h => hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h))
  have h4 : (2 * (2 ^ a * c)).factorization q = c.factorization q := by
    rw [Nat.factorization_mul two_ne_zero h2c,
      Nat.factorization_mul (pow_ne_zero _ two_ne_zero) hc0, Nat.factorization_pow]
    simp [hq2']
  have h5 : (∏ p ∈ S, p).factorization q ≤ 1 := by
    rw [Nat.factorization_prod (fun p hp => (hS p hp).1.ne_zero), Finsupp.finsetSum_apply]
    have hterm : ∀ p ∈ S, p.factorization q = if p = q then 1 else 0 := fun p hp => by
      rw [(hS p hp).1.factorization, Finsupp.single_apply]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
    split_ifs <;> omega
  rw [Nat.factorization_mul (mul_ne_zero two_ne_zero h2c) hprod0, Finsupp.add_apply, h4] at h3
  omega

theorem OMAval_main (a c u : ℕ) (S : Finset ℕ)
    [DecidablePred fun p => ∃ q : ℕ, q.Prime ∧ q ≠ 2 ∧ q % 3 ≠ 1 ∧ q ∣ p + 1]
    (hc : Odd c) (ha : 0 < a)
    (hS : ∀ p ∈ S, p.Prime ∧ ¬ p ∣ 2 ^ a * c)
    (heq : u * (∏ p ∈ S, (1 + p)) = 2 * (2 ^ a * c) * ∏ p ∈ S, p) :
    (S.filter (fun p => ∃ q : ℕ, q.Prime ∧ q ≠ 2 ∧ q % 3 ≠ 1 ∧ q ∣ p + 1)).card ≤
      (c.primeFactors.card + (c + 1)) * c := by
  classical
  have hc0 : c ≠ 0 := by
    rcases hc with ⟨k, hk⟩
    omega
  have hA := OMAval_A a c u S hc hS heq
  have hAc : ∀ q, q.Prime → q ≠ 2 → (S.filter (fun p => q ∣ p + 1)).card ≤ c :=
    fun q hq hq2 => (hA q hq hq2).trans (Nat.succ_le_of_lt (Nat.factorization_lt q hc0))
  have hS2 : ∀ p ∈ S, p ≠ 2 := by
    intro p hp h2
    apply (hS p hp).2
    rw [h2]
    exact dvd_mul_of_dvd_left (dvd_pow_self 2 ha.ne') c
  have hSc : ∀ p ∈ S, c.factorization p = 0 := fun p hp =>
    Nat.factorization_eq_zero_of_not_dvd (fun h => (hS p hp).2 (dvd_mul_of_dvd_right h _))
  have hA1 : ∀ q ∈ S, (S.filter (fun p => q ∣ p + 1)).card ≤ 1 := fun q hq => by
    have h := hA q (hS q hq).1 (hS2 q hq)
    rw [hSc q hq] at h
    exact h
  have hQcard : (S.filter (fun q => q % 3 ≠ 1)).card ≤ c + 1 := by
    have hsub : S.filter (fun q => q % 3 ≠ 1) ⊆ insert 3 (S.filter (fun p => 3 ∣ p + 1)) := by
      intro q hq
      obtain ⟨hqS, hq3⟩ := Finset.mem_filter.mp hq
      by_cases h3 : 3 ∣ q
      · have h3q : q = 3 :=
          ((Nat.prime_dvd_prime_iff_eq Nat.prime_three (hS q hqS).1).mp h3).symm
        rw [h3q]
        exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hqS, by omega⟩)
    calc (S.filter (fun q => q % 3 ≠ 1)).card
        ≤ (insert 3 (S.filter (fun p => 3 ∣ p + 1))).card := Finset.card_le_card hsub
      _ ≤ (S.filter (fun p => 3 ∣ p + 1)).card + 1 := Finset.card_insert_le _ _
      _ ≤ c + 1 := Nat.add_le_add_right (hAc 3 Nat.prime_three (by norm_num)) 1
  have hsubT : S.filter (fun p => ∃ q : ℕ, q.Prime ∧ q ≠ 2 ∧ q % 3 ≠ 1 ∧ q ∣ p + 1) ⊆
      (c.primeFactors.biUnion (fun q => S.filter (fun p => q ∣ p + 1))) ∪
      ((S.filter (fun q => q % 3 ≠ 1)).biUnion (fun q => S.filter (fun p => q ∣ p + 1))) := by
    intro p hp
    obtain ⟨hpS, q, hq, hq2, hq3, hqp⟩ := Finset.mem_filter.mp hp
    have hmem : p ∈ S.filter (fun p => q ∣ p + 1) := Finset.mem_filter.mpr ⟨hpS, hqp⟩
    have hqp' : q ∣ 1 + p := by
      rw [add_comm]
      exact hqp
    have hqN : q ∣ 2 * (2 ^ a * c) * ∏ p ∈ S, p := by
      rw [← heq]
      exact dvd_mul_of_dvd_right (hqp'.trans (Finset.dvd_prod_of_mem (fun p => 1 + p) hpS)) u
    rcases (Nat.Prime.dvd_mul hq).mp hqN with h | h
    · have hqc : q ∣ c := by
        rcases (Nat.Prime.dvd_mul hq).mp h with h | h
        · exact absurd ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h) hq2
        · rcases (Nat.Prime.dvd_mul hq).mp h with h | h
          · exact absurd ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp
              (hq.dvd_of_dvd_pow h)) hq2
          · exact h
      exact Finset.mem_union_left _
        (Finset.mem_biUnion.mpr ⟨q, Nat.mem_primeFactors.mpr ⟨hq, hqc, hc0⟩, hmem⟩)
    · obtain ⟨p', hp'S, hqp2⟩ := (Prime.dvd_finsetProd_iff (Nat.Prime.prime hq) _).mp h
      have hqe : q = p' := (Nat.prime_dvd_prime_iff_eq hq (hS p' hp'S).1).mp hqp2
      rw [← hqe] at hp'S
      exact Finset.mem_union_right _
        (Finset.mem_biUnion.mpr ⟨q, Finset.mem_filter.mpr ⟨hp'S, hq3⟩, hmem⟩)
  have hB1 : (c.primeFactors.biUnion (fun q => S.filter (fun p => q ∣ p + 1))).card ≤
      c.primeFactors.card * c := by
    refine Finset.card_biUnion_le.trans ?_
    have h := Finset.sum_le_card_nsmul c.primeFactors
      (fun q => (S.filter (fun p => q ∣ p + 1)).card) c (by
        intro q hq
        have hqp := Nat.prime_of_mem_primeFactors hq
        have hq2 : q ≠ 2 := by
          rintro rfl
          have h2c : 2 ∣ c := Nat.dvd_of_mem_primeFactors hq
          rcases hc with ⟨k, hk⟩
          omega
        exact hAc q hqp hq2)
    simpa using h
  have hB2 : ((S.filter (fun q => q % 3 ≠ 1)).biUnion
      (fun q => S.filter (fun p => q ∣ p + 1))).card ≤ (S.filter (fun q => q % 3 ≠ 1)).card := by
    refine Finset.card_biUnion_le.trans ?_
    have h := Finset.sum_le_card_nsmul (S.filter (fun q => q % 3 ≠ 1))
      (fun q => (S.filter (fun p => q ∣ p + 1)).card) 1
      (fun q hq => hA1 q (Finset.mem_filter.mp hq).1)
    simpa using h
  have hT := (Finset.card_le_card hsubT).trans (Finset.card_union_le _ _)
  have hcpos : 1 ≤ c := Nat.one_le_iff_ne_zero.mpr hc0
  have h1 : c + 1 ≤ (c + 1) * c := Nat.le_mul_of_pos_right _ (by omega)
  have h2 : (c.primeFactors.card + (c + 1)) * c = c.primeFactors.card * c + (c + 1) * c := by
    ring
  omega

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R6_H1_R1_H2_R2.H1 := by
  intro a c u S hc ha hS heq
  classical
  exact OMAval_main a c u S hc ha hS heq
