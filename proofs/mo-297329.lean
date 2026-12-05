import OMAStatements.S_mo_297329

open Polynomial

private lemma reverse_X_pow_sub_one (n : ℕ) (hn : 1 ≤ n) :
    ((X : ℤ[X]) ^ n - 1).reverse = -((X : ℤ[X]) ^ n - 1) := by
  have hdeg : ((X : ℤ[X]) ^ n - 1).natDegree = n := by
    simpa using (natDegree_X_pow_sub_C (n := n) (r := (1 : ℤ)))
  ext i
  rw [coeff_reverse, hdeg, coeff_neg]
  simp only [coeff_sub, coeff_X_pow, coeff_one]
  by_cases hi : i ≤ n
  · rw [revAt_le hi]
    by_cases h0 : i = 0
    · subst h0
      have hn0 : n ≠ 0 := by omega
      simp [hn0, hn0.symm]
    · by_cases hin : i = n
      · subst hin
        simp [h0, Ne.symm h0]
      · have h1 : n - i ≠ n := by omega
        have h2 : n - i ≠ 0 := by omega
        simp [h0, hin, h1, h2]
  · rw [revAt_eq_self_of_lt (Nat.lt_of_not_ge hi)]
    have h0 : i ≠ 0 := by omega
    have hin : i ≠ n := by omega
    simp [h0, hin]

private lemma reverse_prod {ι : Type*} (s : Finset ι) (f : ι → ℤ[X]) :
    (∏ i ∈ s, f i).reverse = ∏ i ∈ s, (f i).reverse := by
  classical
  induction s using Finset.induction with
  | empty =>
    rw [Finset.prod_empty, Finset.prod_empty, ← C_1, reverse_C, C_1]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, reverse_mul_of_domain, ih, Finset.prod_insert ha]

private lemma reverse_cyclotomic :
    ∀ n : ℕ, 2 ≤ n → (cyclotomic n ℤ).reverse = cyclotomic n ℤ := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    have hpos : 0 < n := by omega
    have hprod : ∏ d ∈ n.divisors, cyclotomic d ℤ = X ^ n - 1 :=
      prod_cyclotomic_eq_X_pow_sub_one hpos ℤ
    have h1_mem : 1 ∈ n.divisors := Nat.one_mem_divisors.mpr hpos.ne'
    have hn_mem : n ∈ n.divisors := Nat.mem_divisors_self n hpos.ne'
    have h1_mem' : 1 ∈ n.divisors.erase n := Finset.mem_erase.mpr ⟨by omega, h1_mem⟩
    have hsplit : ∏ d ∈ n.divisors, cyclotomic d ℤ =
        cyclotomic n ℤ * (cyclotomic 1 ℤ * ∏ d ∈ (n.divisors.erase n).erase 1, cyclotomic d ℤ) := by
      rw [← Finset.mul_prod_erase _ _ hn_mem, ← Finset.mul_prod_erase _ _ h1_mem']
    have hrev := congr_arg Polynomial.reverse hprod
    rw [reverse_X_pow_sub_one n (by omega), ← hprod, hsplit] at hrev
    rw [reverse_mul_of_domain, reverse_mul_of_domain, reverse_prod] at hrev
    have hrev1 : (cyclotomic 1 ℤ).reverse = -cyclotomic 1 ℤ := by
      rw [cyclotomic_one]
      simpa using reverse_X_pow_sub_one 1 le_rfl
    have hrev_rest : ∏ d ∈ (n.divisors.erase n).erase 1, (cyclotomic d ℤ).reverse =
        ∏ d ∈ (n.divisors.erase n).erase 1, cyclotomic d ℤ := by
      apply Finset.prod_congr rfl
      intro d hd
      simp only [Finset.mem_erase, Nat.mem_divisors] at hd
      have hd_lt : d < n := lt_of_le_of_ne (Nat.le_of_dvd hpos hd.2.2.1) hd.2.1
      have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd.2.2.1 hpos
      exact ih d hd_lt (by omega)
    rw [hrev1, hrev_rest] at hrev
    have hne : cyclotomic 1 ℤ * ∏ d ∈ (n.divisors.erase n).erase 1, cyclotomic d ℤ ≠ 0 := by
      apply mul_ne_zero (cyclotomic_ne_zero 1 ℤ)
      exact Finset.prod_ne_zero_iff.mpr fun d _ => cyclotomic_ne_zero d ℤ
    have hrev' : (cyclotomic n ℤ).reverse *
          (cyclotomic 1 ℤ * ∏ d ∈ (n.divisors.erase n).erase 1, cyclotomic d ℤ) =
        cyclotomic n ℤ *
          (cyclotomic 1 ℤ * ∏ d ∈ (n.divisors.erase n).erase 1, cyclotomic d ℤ) := by
      rw [neg_mul, mul_neg] at hrev
      exact neg_injective hrev
    exact mul_right_cancel₀ hne hrev'

private lemma support_card_one_add_X_pow_le (k : ℕ) :
    ((1 : ℤ[X]) + X ^ k).support.card ≤ 2 := by
  have hsub : ((1 : ℤ[X]) + X ^ k).support ⊆ ({0, k} : Finset ℕ) := by
    intro i hi
    rw [mem_support_iff] at hi
    by_contra h
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at h
    apply hi
    simp [coeff_add, coeff_one, coeff_X_pow, h.1, h.2]
  exact (Finset.card_le_card hsub).trans (Finset.card_le_two)

private lemma cyclotomic_support_card_ne_four (n : ℕ) :
    (cyclotomic n ℤ).support.card ≠ 4 := by
  intro hcard
  by_cases hn0 : n = 0
  · subst hn0
    rw [cyclotomic_zero] at hcard
    have hsub : (1 : ℤ[X]).support ⊆ ({0} : Finset ℕ) := by
      intro i hi
      rw [mem_support_iff] at hi
      by_contra h
      simp only [Finset.mem_singleton] at h
      exact hi (by simp [coeff_one, h])
    have hle := Finset.card_le_card hsub
    simp at hle
    omega
  by_cases hn1 : n = 1
  · subst hn1
    rw [cyclotomic_one] at hcard
    have hsub : ((X : ℤ[X]) - 1).support ⊆ ({0, 1} : Finset ℕ) := by
      intro i hi
      rw [mem_support_iff] at hi
      by_contra h
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at h
      exact hi (by simp [coeff_sub, coeff_X, coeff_one, h.1, Ne.symm h.2])
    have hle := (Finset.card_le_card hsub).trans Finset.card_le_two
    omega
  by_cases hpow2 : ∃ j : ℕ, n = 2 ^ (j + 1)
  · rcases hpow2 with ⟨j, rfl⟩
    have hcyc : cyclotomic (2 ^ (j + 1)) ℤ = 1 + X ^ (2 ^ j) := by
      rw [cyclotomic_prime_pow_eq_geom_sum Nat.prime_two]
      simp [Finset.sum_range_succ]
    rw [hcyc] at hcard
    have hle := support_card_one_add_X_pow_le (2 ^ j)
    omega
  -- Now n ≥ 3 and n is not a power of 2
  have hn3 : 3 ≤ n := by
    by_contra hlt
    have hn2 : n = 2 := by omega
    exact hpow2 ⟨0, by omega⟩
  -- Step 1: eval 1 (cyclotomic n ℤ) is odd
  have hodd : Odd (eval 1 (cyclotomic n ℤ)) := by
    by_cases hpp : ∃ p : ℕ, p.Prime ∧ ∃ k : ℕ, p ^ k = n
    · rcases hpp with ⟨p, hp, k, hpk⟩
      have hk0 : k ≠ 0 := by
        intro hk
        subst hk
        simp at hpk
        omega
      obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk0
      have hp2 : p ≠ 2 := by
        intro h2
        subst h2
        exact hpow2 ⟨j, hpk.symm⟩
      have : Fact p.Prime := ⟨hp⟩
      rw [← hpk, eval_one_cyclotomic_prime_pow]
      obtain ⟨t, ht⟩ := hp.odd_of_ne_two hp2
      exact ⟨t, by exact_mod_cast ht⟩
    · rw [eval_one_cyclotomic_not_prime_pow (fun hp k hpk => hpp ⟨_, hp, k, hpk⟩)]
      exact odd_one
  -- Step 2: eval 1 (cyclotomic n ℤ) is even
  set f : ℤ[X] := cyclotomic n ℤ
  have hrev : f.reverse = f := reverse_cyclotomic n (by omega)
  have hdeg_even : Even f.natDegree := by
    rw [natDegree_cyclotomic]
    exact Nat.totient_even (by omega)
  rcases hdeg_even with ⟨m, hm⟩
  have hdeg : f.natDegree = 2 * m := by omega
  have hcoeff_sym : ∀ i ≤ 2 * m, f.coeff (2 * m - i) = f.coeff i := by
    intro i hi
    have h1 := congr_arg (fun p => p.coeff i) hrev
    rw [coeff_reverse, hdeg, revAt_le hi] at h1
    exact h1
  let S_lt := f.support.filter (· < m)
  let S_gt := f.support.filter (m < ·)
  let S_eq := f.support.filter (· = m)
  have hpart_disj1 : Disjoint S_lt S_gt := by
    rw [Finset.disjoint_filter]
    intro i _ h1 h2
    omega
  have hpart_disj2 : Disjoint (S_lt ∪ S_gt) S_eq := by
    rw [Finset.disjoint_left]
    intro i hi h2
    simp only [S_lt, S_gt, S_eq, Finset.mem_union, Finset.mem_filter] at hi h2
    omega
  have hpart_union : S_lt ∪ S_gt ∪ S_eq = f.support := by
    ext i
    simp only [S_lt, S_gt, S_eq, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
    · intro h
      rcases lt_trichotomy i m with hlt | heq | hgt
      · exact Or.inl (Or.inl ⟨h, hlt⟩)
      · exact Or.inr ⟨h, heq⟩
      · exact Or.inl (Or.inr ⟨h, hgt⟩)
  have hcard_eq : S_lt.card = S_gt.card := by
    refine Finset.card_bij (fun i _ => 2 * m - i) ?_ ?_ ?_
    · intro i hi
      simp only [S_lt, S_gt, Finset.mem_filter, mem_support_iff] at hi ⊢
      refine ⟨?_, by omega⟩
      rw [hcoeff_sym i (by omega)]
      exact hi.1
    · intro i hi j hj hij
      simp only [S_lt, Finset.mem_filter] at hi hj
      omega
    · intro j hj
      simp only [S_gt, Finset.mem_filter] at hj
      have hj_le : j ≤ 2 * m := by
        rw [← hdeg]
        exact le_natDegree_of_mem_supp j hj.1
      refine ⟨2 * m - j, ?_, by omega⟩
      simp only [S_lt, Finset.mem_filter, mem_support_iff]
      refine ⟨?_, by omega⟩
      rw [hcoeff_sym j hj_le]
      exact mem_support_iff.mp hj.1
  have hsum_eq : ∑ i ∈ S_lt, f.coeff i = ∑ j ∈ S_gt, f.coeff j := by
    refine Finset.sum_bij (fun i _ => 2 * m - i) ?_ ?_ ?_ ?_
    · intro i hi
      simp only [S_lt, S_gt, Finset.mem_filter, mem_support_iff] at hi ⊢
      refine ⟨?_, by omega⟩
      rw [hcoeff_sym i (by omega)]
      exact hi.1
    · intro i hi j hj hij
      simp only [S_lt, Finset.mem_filter] at hi hj
      omega
    · intro j hj
      simp only [S_gt, Finset.mem_filter] at hj
      have hj_le : j ≤ 2 * m := by
        rw [← hdeg]
        exact le_natDegree_of_mem_supp j hj.1
      refine ⟨2 * m - j, ?_, by omega⟩
      simp only [S_lt, Finset.mem_filter, mem_support_iff]
      refine ⟨?_, by omega⟩
      rw [hcoeff_sym j hj_le]
      exact mem_support_iff.mp hj.1
    · intro i hi
      simp only [S_lt, Finset.mem_filter] at hi
      exact (hcoeff_sym i (by omega)).symm
  have hcard_split : f.support.card = S_lt.card + S_gt.card + S_eq.card := by
    rw [← hpart_union, Finset.card_union_of_disjoint hpart_disj2,
      Finset.card_union_of_disjoint hpart_disj1]
  have hSeq_le : S_eq.card ≤ 1 := by
    have hsub : S_eq ⊆ {m} := by
      intro i hi
      simp only [S_eq, Finset.mem_filter, Finset.mem_singleton] at hi ⊢
      exact hi.2
    exact (Finset.card_le_card hsub).trans (by simp)
  have hSeq_zero : S_eq.card = 0 := by omega
  have hSeq_empty : S_eq = ∅ := Finset.card_eq_zero.mp hSeq_zero
  have heval_even : Even (eval 1 f) := by
    rw [eval_eq_sum]
    simp only [Polynomial.sum, one_pow, mul_one]
    rw [← hpart_union, Finset.sum_union hpart_disj2, Finset.sum_union hpart_disj1,
      hSeq_empty, Finset.sum_empty, add_zero, ← hsum_eq]
    exact ⟨∑ i ∈ S_lt, f.coeff i, rfl⟩
  -- Contradiction between Even and Odd
  rcases heval_even with ⟨a, ha⟩
  rcases hodd with ⟨b, hb⟩
  omega

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_297329.main) := by
  intro hmain
  have h4 := hmain 4 (by omega)
  obtain ⟨n, hn⟩ := h4.nonempty
  exact cyclotomic_support_card_ne_four n hn
