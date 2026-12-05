import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R3_H1_R1_H3_R1

-- Credit: @Oceanswave

/-!
Proof of `OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R3_H1_R1_H3_R1.H2`.

We first establish the multiplicative Euler product for any unitary perfect number `n`:
bijecting subsets `S ⊆ n.primeFactors` with unitary divisors `d = ∏ p ∈ S, p ^ n.factorization p`
gives `∏ p ∈ n.primeFactors, (p ^ n.factorization p + 1) = 2 * n`.
If `n` were odd, every prime factor `p` would be odd so `2 ∣ p ^ n.factorization p + 1`; having 0
or 1 prime factor gives `1 = 2 * n` or `p^a + 1 = 2 * p^a`, while having at least 2 prime factors
forces `4 ∣ 2 * n`, contradiction. Hence `2 ∣ n`. Similarly, `n` cannot have only the prime factor
`2`, as `2^a + 1 = 2 * 2^a` is impossible for `a ≥ 1`; thus `n` also has an odd prime factor.
-/

private lemma unitary_euler_product {n : ℕ} (hup : Erdos1052.IsUnitaryPerfect n) :
    ∏ p ∈ n.primeFactors, (p ^ n.factorization p + 1) = 2 * n := by
  obtain ⟨hsum, hpos⟩ := hup
  have hn0 : n ≠ 0 := hpos.ne'
  let U : Finset ℕ := insert n (Erdos1052.properUnitaryDivisors n)
  have hn_not : n ∉ Erdos1052.properUnitaryDivisors n := by
    intro h
    simp only [Erdos1052.properUnitaryDivisors, Finset.mem_filter, Finset.mem_Ico] at h
    omega
  have hUsum : ∑ d ∈ U, d = 2 * n := by
    rw [Finset.sum_insert hn_not, hsum]
    omega
  let f : Finset ℕ → ℕ := fun S => ∏ p ∈ S, p ^ n.factorization p
  have hf_prod : ∀ S ⊆ n.primeFactors, f S * f (n.primeFactors \ S) = n := by
    intro S hS
    dsimp only [f]
    rw [← Finset.prod_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hS,
      ← Nat.support_factorization]
    exact Nat.prod_factorization_pow_eq_self hn0
  have hf_pos : ∀ S ⊆ n.primeFactors, 0 < f S := by
    intro S hS
    exact Finset.prod_pos fun p hp => pow_pos (Nat.prime_of_mem_primeFactors (hS hp)).pos _
  have hf_cop : ∀ S ⊆ n.primeFactors, (f S).Coprime (f (n.primeFactors \ S)) := by
    intro S hS
    refine Nat.Coprime.prod_left fun p hp => Nat.Coprime.prod_right fun q hq => ?_
    have hp_pr : p.Prime := Nat.prime_of_mem_primeFactors (hS hp)
    have hq_pr : q.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp hq).1
    have hpq : p ≠ q := fun h => (Finset.mem_sdiff.mp hq).2 (h ▸ hp)
    exact ((Nat.coprime_primes hp_pr hq_pr).mpr hpq).pow _ _
  have hf_pf : ∀ S ⊆ n.primeFactors, (f S).primeFactors = S := by
    intro S hS
    ext q
    constructor
    · intro hq
      have hq_pr : q.Prime := Nat.prime_of_mem_primeFactors hq
      have hq_dvd : q ∣ f S := Nat.dvd_of_mem_primeFactors hq
      obtain ⟨p, hpS, hqp⟩ := (hq_pr.prime.dvd_finsetProd_iff _).mp hq_dvd
      have hp_pr : p.Prime := Nat.prime_of_mem_primeFactors (hS hpS)
      have hqeq : q = p := (Nat.prime_dvd_prime_iff_eq hq_pr hp_pr).mp (hq_pr.dvd_of_dvd_pow hqp)
      exact hqeq ▸ hpS
    · intro hq
      have hq_pr : q.Prime := Nat.prime_of_mem_primeFactors (hS hq)
      have hq_fac : n.factorization q ≠ 0 :=
        Finsupp.mem_support_iff.mp (n.support_factorization.symm ▸ hS hq)
      have hq_dvd : q ∣ f S :=
        (dvd_pow_self q hq_fac).trans (Finset.dvd_prod_of_mem (fun p => p ^ n.factorization p) hq)
      exact Nat.mem_primeFactors.mpr ⟨hq_pr, hq_dvd, (hf_pos S hS).ne'⟩
  have hf_inj : Set.InjOn f (n.primeFactors.powerset : Set (Finset ℕ)) := by
    intro S1 hS1 S2 hS2 heq
    rw [← hf_pf S1 (Finset.mem_powerset.mp hS1), ← hf_pf S2 (Finset.mem_powerset.mp hS2), heq]
  have himg : n.primeFactors.powerset.image f = U := by
    ext d
    constructor
    · intro hd
      obtain ⟨S, hS, rfl⟩ := Finset.mem_image.mp hd
      have hSsub := Finset.mem_powerset.mp hS
      have hprod := hf_prod S hSsub
      have hfp := hf_pos S hSsub
      have hdvd : f S ∣ n := ⟨f (n.primeFactors \ S), hprod.symm⟩
      have hdiv : n / f S = f (n.primeFactors \ S) := by
        conv_lhs => rw [← hprod, Nat.mul_div_cancel_left _ hfp]
      rcases lt_or_eq_of_le (Nat.le_of_dvd hpos hdvd) with hlt | heq
      · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr
          ⟨Finset.mem_Ico.mpr ⟨hfp, hlt⟩, hdvd, hdiv.symm ▸ hf_cop S hSsub⟩)
      · exact heq ▸ Finset.mem_insert_self n _
    · intro hd
      have hdata : 0 < d ∧ d ∣ n ∧ d.Coprime (n / d) := by
        rcases Finset.mem_insert.mp hd with rfl | hd'
        · exact ⟨hpos, dvd_refl d, by rw [Nat.div_self hpos]; exact Nat.coprime_one_right d⟩
        · obtain ⟨hIco, hdvd, hcop⟩ := Finset.mem_filter.mp hd'
          exact ⟨(Finset.mem_Ico.mp hIco).1, hdvd, hcop⟩
      obtain ⟨hd_pos, hd_dvd, hd_cop⟩ := hdata
      have hSsub : d.primeFactors ⊆ n.primeFactors := Nat.primeFactors_mono hd_dvd hn0
      refine Finset.mem_image.mpr ⟨d.primeFactors, Finset.mem_powerset.mpr hSsub, ?_⟩
      have hmul : d * (n / d) = n := Nat.mul_div_cancel' hd_dvd
      have hnd0 : n / d ≠ 0 := fun h => by rw [h, mul_zero] at hmul; exact hn0 hmul.symm
      have hfac_eq : ∀ p ∈ d.primeFactors, n.factorization p = d.factorization p := by
        intro p hp
        have hp_pr : p.Prime := Nat.prime_of_mem_primeFactors hp
        have hp_d : p ∣ d := Nat.dvd_of_mem_primeFactors hp
        have hp_not_nd : ¬ p ∣ n / d := by
          intro hp_nd
          have h1 : p ∣ Nat.gcd d (n / d) := Nat.dvd_gcd hp_d hp_nd
          rw [hd_cop.gcd_eq_one] at h1
          exact hp_pr.ne_one (Nat.dvd_one.mp h1)
        rw [← hmul, Nat.factorization_mul hd_pos.ne' hnd0, Finsupp.add_apply,
          Nat.factorization_eq_zero_of_not_dvd hp_not_nd, add_zero]
      dsimp only [f]
      rw [Finset.prod_congr rfl fun p hp => congr_arg (p ^ ·) (hfac_eq p hp),
        ← Nat.support_factorization]
      exact Nat.prod_factorization_pow_eq_self hd_pos.ne'
  calc
    ∏ p ∈ n.primeFactors, (p ^ n.factorization p + 1)
        = ∑ S ∈ n.primeFactors.powerset, f S := Finset.prod_add_one n.primeFactors
    _ = ∑ d ∈ U, d := by rw [← himg, Finset.sum_image hf_inj]
    _ = 2 * n := hUsum

theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R3_H1_R1_H3_R1.H2 := by
  dsimp only [OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R3_H1_R1_H3_R1.H2]
  intro n hup
  have hpos : 0 < n := hup.2
  have hn0 : n ≠ 0 := hpos.ne'
  have heuler := unitary_euler_product hup
  have h2dvd : 2 ∣ n := by
    by_contra hodd
    have h2_each : ∀ p ∈ n.primeFactors, 2 ∣ p ^ n.factorization p + 1 := by
      intro p hp
      have hp_pr : p.Prime := Nat.prime_of_mem_primeFactors hp
      have hp_ne2 : p ≠ 2 := fun h => hodd (h ▸ Nat.dvd_of_mem_primeFactors hp)
      have hp_odd : Odd p := Nat.odd_iff.mpr (hp_pr.eq_two_or_odd.resolve_left hp_ne2)
      have hpow_odd : Odd (p ^ n.factorization p) := hp_odd.pow
      obtain ⟨k, hk⟩ := hpow_odd
      exact ⟨k + 1, by omega⟩
    by_cases h0 : n.primeFactors.card = 0
    · have hempty : n.primeFactors = ∅ := Finset.card_eq_zero.mp h0
      rw [hempty, Finset.prod_empty] at heuler
      omega
    · by_cases h1 : n.primeFactors.card = 1
      · obtain ⟨p, hp⟩ := Finset.card_eq_one.mp h1
        have hnp : n = p ^ n.factorization p := by
          have h := Nat.prod_factorization_pow_eq_self hn0
          change ∏ q ∈ n.factorization.support, q ^ n.factorization q = n at h
          rw [Nat.support_factorization, hp, Finset.prod_singleton] at h
          exact h.symm
        have hpmem : p ∈ n.primeFactors := hp ▸ Finset.mem_singleton_self p
        have hp2 : 2 ≤ p := (Nat.prime_of_mem_primeFactors hpmem).two_le
        have hfac1 : n.factorization p ≠ 0 :=
          Finsupp.mem_support_iff.mp (n.support_factorization.symm ▸ hpmem)
        have hn2 : 2 ≤ n := by
          rw [hnp]
          exact le_trans hp2 (Nat.le_self_pow hfac1 p)
        rw [hp, Finset.prod_singleton] at heuler
        omega
      · obtain ⟨p, hp, q, hq, hpq⟩ := Finset.one_lt_card.mp (by omega : 1 < n.primeFactors.card)
        have hsub : ({p, q} : Finset ℕ) ⊆ n.primeFactors :=
          Finset.insert_subset_iff.mpr ⟨hp, Finset.singleton_subset_iff.mpr hq⟩
        have hdvd_prod : (p ^ n.factorization p + 1) * (q ^ n.factorization q + 1) ∣ 2 * n := by
          rw [← heuler, ← Finset.prod_pair (f := fun r => r ^ n.factorization r + 1) hpq]
          exact Finset.prod_dvd_prod_of_subset _ _ _ hsub
        have h4 : 4 ∣ 2 * n :=
          (mul_dvd_mul (h2_each p hp) (h2_each q hq)).trans hdvd_prod
        obtain ⟨k, hk⟩ := h4
        exact hodd ⟨k, by omega⟩
  refine ⟨h2dvd, ?_⟩
  by_contra hno_odd
  have hsub2 : n.primeFactors ⊆ {2} := by
    intro p hp
    rw [Finset.mem_singleton]
    by_contra hp2
    exact hno_odd ⟨p, hp, hp2⟩
  have h2mem : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2dvd, hn0⟩
  have hpf2 : n.primeFactors = {2} :=
    Finset.Subset.antisymm hsub2 (Finset.singleton_subset_iff.mpr h2mem)
  have hn2 : n = 2 ^ n.factorization 2 := by
    have h := Nat.prod_factorization_pow_eq_self hn0
    change ∏ q ∈ n.factorization.support, q ^ n.factorization q = n at h
    rw [Nat.support_factorization, hpf2, Finset.prod_singleton] at h
    exact h.symm
  have hge2 : 2 ≤ n := Nat.le_of_dvd hpos h2dvd
  rw [hpf2, Finset.prod_singleton] at heuler
  omega
