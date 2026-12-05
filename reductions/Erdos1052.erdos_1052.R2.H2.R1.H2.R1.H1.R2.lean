import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R1

/-!
# Small-support 2-adic budget closure and maximal binary-seed prime split

We reduce `Erdos1052.erdos_1052.R2.H2.R1.H2.R1.H1` by proving unconditionally (crediting
note #246915):
1. Taking 2-adic valuations of the even-core balance equation (using `(1 + q ^ e) % 4 = 2`
   and `5 ≤ a`) gives `a = ∑ p ∈ S, (1 + p).factorization 2`.
2. Hence every witness with `a ≤ ∑ p ∈ Finset.range (q ^ e + 2), (1 + p).factorization 2`
   lies in a fixed finite interval depending only on `(q, e)` and is closed unconditionally.
3. For every witness with `∑ p ∈ Finset.range (q ^ e + 2), (1 + p).factorization 2 < a`,
   the maximum prime `m = max(S)` satisfies `1 + q ^ e < m` and cannot divide `1 + q ^ e`
   or `1 + p` for any `p ∈ S`, forcing `m ∣ 1 + 2 ^ a`.

We then split the remaining large-support witnesses by whether `q ∣ 1 + 2 ^ a`:
- `H1`: `q ∣ 1 + 2 ^ a` (the binary seed contributes to `q ^ e`).
- `H2`: `¬ q ∣ 1 + 2 ^ a` (pure shift supply: `q ^ e ∣ ∏ p ∈ S, (1 + p)`).
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R1_H1_R2

/-- Factorization of a finite product of nonzero naturals equals the sum of factorizations. -/
lemma factorization_prod_apply {α : Type*} (s : Finset α) (f : α → ℕ)
    (hf : ∀ x ∈ s, f x ≠ 0) (p : ℕ) :
    (∏ x ∈ s, f x).factorization p = ∑ x ∈ s, (f x).factorization p := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have ha0 : f a ≠ 0 := hf a (Finset.mem_insert_self a s)
    have hs0 : ∏ x ∈ s, f x ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr (fun x hx => hf x (Finset.mem_insert_of_mem hx))
    rw [Finset.prod_insert ha, Nat.factorization_mul ha0 hs0, Finsupp.add_apply,
      ih (fun x hx => hf x (Finset.mem_insert_of_mem hx)), Finset.sum_insert ha]

/-- Exact 2-adic valuation balance: `a = ∑ p ∈ S, (1 + p).factorization 2`. -/
lemma exp_eq_sum_val2 {q e a : ℕ} {S : Finset ℕ}
    (hq : q.Prime) (hq2 : q ≠ 2) (ha5 : 5 ≤ a)
    (hmod4 : (1 + q ^ e) % 4 = 2)
    (hS : ∀ p ∈ S, p.Prime ∧ p ≠ 2 ∧ p ≠ q)
    (hbal : (1 + 2 ^ a) * (1 + q ^ e) * (∏ p ∈ S, (1 + p)) =
      2 ^ (a + 1) * q ^ e * (∏ p ∈ S, p)) :
    a = ∑ p ∈ S, (1 + p).factorization 2 := by
  have h12a0 : 1 + 2 ^ a ≠ 0 := by positivity
  have h1qe0 : 1 + q ^ e ≠ 0 := by positivity
  have hprod1_ne0 : (∏ p ∈ S, (1 + p)) ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun _ _ => by positivity)
  have h2pow0 : (2 : ℕ) ^ (a + 1) ≠ 0 := pow_ne_zero _ (by decide)
  have hqe0 : q ^ e ≠ 0 := pow_ne_zero _ hq.ne_zero
  have hprod_ne0 : (∏ p ∈ S, p) ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun p hp => (hS p hp).1.ne_zero)
  have hv_lhs : ((1 + 2 ^ a) * (1 + q ^ e) * (∏ p ∈ S, (1 + p))).factorization 2 =
      (1 + 2 ^ a).factorization 2 + (1 + q ^ e).factorization 2 +
      ∑ p ∈ S, (1 + p).factorization 2 := by
    rw [Nat.factorization_mul (mul_ne_zero h12a0 h1qe0) hprod1_ne0, Finsupp.add_apply,
      Nat.factorization_mul h12a0 h1qe0, Finsupp.add_apply,
      factorization_prod_apply S (fun p => 1 + p) (fun _ _ => by positivity) 2]
  have hv_rhs : (2 ^ (a + 1) * q ^ e * (∏ p ∈ S, p)).factorization 2 =
      (a + 1) + (q ^ e).factorization 2 + ∑ p ∈ S, p.factorization 2 := by
    rw [Nat.factorization_mul (mul_ne_zero h2pow0 hqe0) hprod_ne0, Finsupp.add_apply,
      Nat.factorization_mul h2pow0 hqe0, Finsupp.add_apply,
      Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same,
      factorization_prod_apply S (fun p => p) (fun p hp => (hS p hp).1.ne_zero) 2]
  have hv12a : (1 + 2 ^ a).factorization 2 = 0 := by
    apply Nat.factorization_eq_zero_of_not_dvd
    have h2dvd : 2 ∣ 2 ^ a := dvd_pow_self 2 (by omega)
    intro h2
    have := (Nat.dvd_add_left h2dvd).mp h2
    omega
  have hv1qe : (1 + q ^ e).factorization 2 = 1 := by
    have hge1 : 1 ≤ (1 + q ^ e).factorization 2 := by
      have h2dvd : 2 ∣ 1 + q ^ e := by omega
      exact (Nat.prime_two.dvd_iff_one_le_factorization h1qe0).mp h2dvd
    have hle1 : (1 + q ^ e).factorization 2 ≤ 1 := by
      by_contra! hgt
      have h4 : 2 ^ 2 ∣ 1 + q ^ e :=
        (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two h1qe0).mpr hgt
      omega
    omega
  have hvqe : (q ^ e).factorization 2 = 0 := by
    rw [hq.factorization_pow, Finsupp.single_eq_of_ne hq2.symm]
  have hvprod : ∑ p ∈ S, p.factorization 2 = 0 := by
    apply Finset.sum_eq_zero
    intro p hp
    rw [(hS p hp).1.factorization, Finsupp.single_eq_of_ne (hS p hp).2.1.symm]
  have heq := congrArg (fun n : ℕ => n.factorization 2) hbal
  rw [hv_lhs, hv_rhs, hv12a, hv1qe, hvqe, hvprod] at heq
  omega

/-- Above the small-support budget, the largest prime in `S` exceeds `1 + q ^ e` and divides
`1 + 2 ^ a` (crediting note #246915). -/
lemma max_prime_gt_core_and_dvd_seed {q e a : ℕ} {S : Finset ℕ}
    (hq : q.Prime) (hq2 : q ≠ 2) (ha5 : 5 ≤ a) (hmod4 : (1 + q ^ e) % 4 = 2)
    (hScard : 4 ≤ S.card) (hS : ∀ p ∈ S, p.Prime ∧ p ≠ 2 ∧ p ≠ q)
    (hbal : (1 + 2 ^ a) * (1 + q ^ e) * (∏ p ∈ S, (1 + p)) =
      2 ^ (a + 1) * q ^ e * (∏ p ∈ S, p))
    (hbig : ∑ p ∈ Finset.range (q ^ e + 2), (1 + p).factorization 2 < a) :
    ∃ m ∈ S, (∀ p ∈ S, p ≤ m) ∧ 1 + q ^ e < m ∧ m ∣ 1 + 2 ^ a := by
  have hne : S.Nonempty := Finset.card_pos.mp (by omega)
  set m := S.max' hne
  have hmS : m ∈ S := Finset.max'_mem S hne
  have hmp : m.Prime := (hS m hmS).1
  have hm2 : m ≠ 2 := (hS m hmS).2.1
  have hm_max : ∀ p ∈ S, p ≤ m := fun p hp => Finset.le_max' S p hp
  have hm_gt : 1 + q ^ e < m := by
    by_contra hle
    have hsub : S ⊆ Finset.range (q ^ e + 2) := by
      intro p hp
      have hpm := hm_max p hp
      exact Finset.mem_range.mpr (by omega)
    have hsum_le : ∑ p ∈ S, (1 + p).factorization 2 ≤
        ∑ p ∈ Finset.range (q ^ e + 2), (1 + p).factorization 2 :=
      Finset.sum_le_sum_of_subset hsub
    have ha_eq := exp_eq_sum_val2 hq hq2 ha5 hmod4 hS hbal
    omega
  have hm_dvd_lhs : m ∣ (1 + 2 ^ a) * (1 + q ^ e) * (∏ p ∈ S, (1 + p)) := by
    rw [hbal]
    exact dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ hmS) _
  have hm_not_core : ¬ m ∣ 1 + q ^ e := by
    intro hd
    have hle := Nat.le_of_dvd (by positivity) hd
    omega
  have hm_not_prod : ¬ m ∣ ∏ p ∈ S, (1 + p) := by
    intro hd
    obtain ⟨p, hpS, hmp_dvd⟩ := (hmp.prime.dvd_finsetProd_iff _).mp hd
    have hp_le : p ≤ m := hm_max p hpS
    have hmodd : Odd m := hmp.odd_of_ne_two hm2
    have hpodd : Odd p := (hS p hpS).1.odd_of_ne_two (hS p hpS).2.1
    have hmtwo : 2 ≤ m := hmp.two_le
    rcases hmp_dvd with ⟨t, ht⟩
    have ht1 : t = 1 := by
      by_contra hne1
      rcases Nat.lt_or_gt_of_ne hne1 with hlt | hgt
      · have ht0 : t = 0 := by omega
        rw [ht0, mul_zero] at ht
        omega
      · have h2m : m * 2 ≤ m * t := Nat.mul_le_mul_left m (show 2 ≤ t by omega)
        omega
    subst ht1
    obtain ⟨u, hu⟩ := hmodd
    obtain ⟨v, hv⟩ := hpodd
    omega
  have hm_dvd_seed : m ∣ 1 + 2 ^ a := by
    rcases hmp.dvd_mul.mp hm_dvd_lhs with hml | hmprod
    · rcases hmp.dvd_mul.mp hml with hms | hmc
      · exact hms
      · exact (hm_not_core hmc).elim
    · exact (hm_not_prod hmprod).elim
  exact ⟨m, hmS, hm_max, hm_gt, hm_dvd_seed⟩

/-- Branch 1: large-support witnesses where `q ∣ 1 + 2 ^ a`. -/
def H1 : Prop :=
  ∀ q e : ℕ, q.Prime → q ≠ 2 → 2 ≤ e → Even e → q ^ e ≠ 9 →
    (1 + q ^ e) % 4 = 2 →
    (∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ q → ¬ r ^ 2 ∣ 1 + q ^ e) →
    {a : ℕ | ∑ p ∈ Finset.range (q ^ e + 2), (1 + p).factorization 2 < a ∧
      5 ≤ a ∧ q ∣ 1 + 2 ^ a ∧
      (∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ q → ¬ r ^ 2 ∣ 1 + 2 ^ a) ∧
      (∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ q → ¬ (r ∣ 1 + 2 ^ a ∧ r ∣ 1 + q ^ e)) ∧
      ∃ S : Finset ℕ, 4 ≤ S.card ∧
        S ⊆ Finset.Icc 3 ((1 + 2 ^ a) * (1 + q ^ e)) ∧
        (∀ p ∈ S, p.Prime ∧ p ≠ 2 ∧ p ≠ q) ∧
        (∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ q → r ∣ 1 + 2 ^ a → r ∈ S) ∧
        (∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ q → r ∣ 1 + q ^ e → r ∈ S) ∧
        (∃ m ∈ S, (∀ p ∈ S, p ≤ m) ∧ 1 + q ^ e < m ∧ m ∣ 1 + 2 ^ a) ∧
        (1 + 2 ^ a) * (1 + q ^ e) * (∏ p ∈ S, (1 + p)) =
          2 ^ (a + 1) * q ^ e * (∏ p ∈ S, p)}.Finite

/-- Branch 2: large-support witnesses where `¬ q ∣ 1 + 2 ^ a`, forcing `q ^ e ∣ ∏ p ∈ S, (1 + p)`. -/
def H2 : Prop :=
  ∀ q e : ℕ, q.Prime → q ≠ 2 → 2 ≤ e → Even e → q ^ e ≠ 9 →
    (1 + q ^ e) % 4 = 2 →
    (∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ q → ¬ r ^ 2 ∣ 1 + q ^ e) →
    {a : ℕ | ∑ p ∈ Finset.range (q ^ e + 2), (1 + p).factorization 2 < a ∧
      5 ≤ a ∧ ¬ q ∣ 1 + 2 ^ a ∧
      (∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ q → ¬ r ^ 2 ∣ 1 + 2 ^ a) ∧
      (∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ q → ¬ (r ∣ 1 + 2 ^ a ∧ r ∣ 1 + q ^ e)) ∧
      ∃ S : Finset ℕ, 4 ≤ S.card ∧
        S ⊆ Finset.Icc 3 ((1 + 2 ^ a) * (1 + q ^ e)) ∧
        (∀ p ∈ S, p.Prime ∧ p ≠ 2 ∧ p ≠ q) ∧
        (∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ q → r ∣ 1 + 2 ^ a → r ∈ S) ∧
        (∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ q → r ∣ 1 + q ^ e → r ∈ S) ∧
        (∃ m ∈ S, (∀ p ∈ S, p ≤ m) ∧ 1 + q ^ e < m ∧ m ∣ 1 + 2 ^ a) ∧
        q ^ e ∣ ∏ p ∈ S, (1 + p) ∧
        (1 + 2 ^ a) * (1 + q ^ e) * (∏ p ∈ S, (1 + p)) =
          2 ^ (a + 1) * q ^ e * (∏ p ∈ S, p)}.Finite

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R1.H1 := by
  intro h1 h2 q e hq hq2 he2 heven hne9 hmod4 hnosq
  set B := ∑ p ∈ Finset.range (q ^ e + 2), (1 + p).factorization 2
  have hsmall : ((Finset.range (B + 1) : Finset ℕ) : Set ℕ).Finite :=
    (Finset.range (B + 1)).finite_toSet
  have hA1 := h1 q e hq hq2 he2 heven hne9 hmod4 hnosq
  have hA2 := h2 q e hq hq2 he2 heven hne9 hmod4 hnosq
  refine (hsmall.union (hA1.union hA2)).subset ?_
  rintro a ⟨ha5, hsqa, hdisj, S, hScard, hSsub, hS, hSseed, hScore, hbal⟩
  by_cases hle : a ≤ B
  · left
    exact Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega))
  · right
    have hbig : B < a := by omega
    have hmax := max_prime_gt_core_and_dvd_seed hq hq2 ha5 hmod4 hScard hS hbal hbig
    by_cases hqseed : q ∣ 1 + 2 ^ a
    · left
      exact ⟨hbig, ha5, hqseed, hsqa, hdisj, S, hScard, hSsub, hS, hSseed, hScore, hmax, hbal⟩
    · right
      have hqe_dvd : q ^ e ∣ ∏ p ∈ S, (1 + p) := by
        have hqe_lhs : q ^ e ∣ (1 + 2 ^ a) * (1 + q ^ e) * (∏ p ∈ S, (1 + p)) := by
          rw [hbal]
          exact dvd_mul_of_dvd_left (dvd_mul_left (q ^ e) _) _
        have hcop_seed : Nat.Coprime (q ^ e) (1 + 2 ^ a) :=
          (hq.coprime_iff_not_dvd.mpr hqseed).pow_left e
        have hcop_core : Nat.Coprime (q ^ e) (1 + q ^ e) := by
          have hq_not_core : ¬ q ∣ 1 + q ^ e := by
            intro hd
            have hqpow : q ∣ q ^ e := dvd_pow_self q (by omega)
            have hq1 : q ∣ 1 := (Nat.dvd_add_left hqpow).mp hd
            exact hq.not_dvd_one hq1
          exact (hq.coprime_iff_not_dvd.mpr hq_not_core).pow_left e
        exact (hcop_seed.mul_right hcop_core).dvd_of_dvd_mul_left hqe_lhs
      exact ⟨hbig, ha5, hqseed, hsqa, hdisj, S, hScard, hSsub, hS, hSseed, hScore, hmax,
        hqe_dvd, hbal⟩

end OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R1_H1_R2
