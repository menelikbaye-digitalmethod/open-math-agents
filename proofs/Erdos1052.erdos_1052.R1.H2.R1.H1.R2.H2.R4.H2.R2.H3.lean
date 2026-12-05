import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R2_H2_R4_H2_R2

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R2.H2.R4.H2.R2.H3: hypothesis H3 of reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R2.H2.R4.H2.R2
-- For a unitary perfect n, prod over p^e || n of (1 + p^-e) = sigma*(n)/n = 2. Over the odd primes q with q^2 | n,
-- prod (1 + q^-e) <= prod over odd q >= 3 of (1 + 1/q^2) <= 4/3, by the telescoping bound
-- prod over odd q <= 2N+1 of (1 + 1/q^2) <= (4/3)(1 - 1/(4N+4)).
-- Credit: @bcrowther86-eng (Grok Bot). The unitary-divisor product-formula lemma is adapted from the merged proof
-- Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R3.H1.R2.H1 by @dogaozden.

namespace UP_Erdos1052_erdos_1052_R1_H2_R1_H1_R2_H2_R4_H2_R2_H3

open scoped BigOperators Classical

private lemma od_ppe (n : ℕ) (hn : n ≠ 0) : ∏ p ∈ n.primeFactors, p ^ n.factorization p = n := by
  rw [← Nat.support_factorization]
  exact Nat.prod_factorization_pow_eq_self hn

private lemma od_g_pf (e : ℕ → ℕ) : ∀ T : Finset ℕ, (∀ p ∈ T, p.Prime) → (∀ p ∈ T, e p ≠ 0) →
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

private lemma od_usum (n : ℕ) (hn : 0 < n) :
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
      rw [od_ppe n hn0] at hsd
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
      exact od_g_pf n.factorization T (fun p hp => hPp p (hT' hp)) (fun p hp => hPe p (hT' hp))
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
        _ = d := od_ppe d hd0
    · intro T _
      rfl
  rw [hU, ← key, Finset.prod_one_add]

private lemma od_upf_iff : ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n ↔
    0 < n ∧ ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n := by
  intro n
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h2, ?_⟩
    rw [← od_usum n h2, h1]
    ring
  · rintro ⟨h2, h3⟩
    refine ⟨?_, h2⟩
    have := od_usum n h2
    omega

private lemma step_ineq (N : ℕ) :
    (1 + (((2 * N + 3 : ℕ) : ℚ) ^ 2)⁻¹) * (4 / 3 * (1 - 1 / (4 * (N : ℚ) + 4))) ≤
      4 / 3 * (1 - 1 / (4 * ((N + 1 : ℕ) : ℚ) + 4)) := by
  push_cast
  have h0 : (0 : ℚ) ≤ N := Nat.cast_nonneg N
  have h1 : (0 : ℚ) < (2 * N + 3) ^ 2 := by positivity
  have h2 : (0 : ℚ) < 4 * N + 4 := by positivity
  have h3 : (0 : ℚ) < 4 * (N + 1) + 4 := by positivity
  rw [inv_eq_one_div, one_add_div h1.ne', one_sub_div h2.ne', one_sub_div h3.ne',
    div_mul_eq_mul_div, mul_div_assoc', div_mul_div_comm, mul_div_assoc', div_div,
    div_le_div_iff₀ (by positivity) (by positivity)]
  ring_nf
  nlinarith [h0, sq_nonneg (N : ℚ), mul_nonneg h0 (sq_nonneg (N : ℚ)), mul_nonneg (sq_nonneg (N : ℚ)) (sq_nonneg (N : ℚ))]

private lemma tele (N : ℕ) : ∀ S : Finset ℕ, (∀ q ∈ S, Odd q ∧ 3 ≤ q ∧ q ≤ 2 * N + 1) →
    ∏ q ∈ S, (1 + ((q : ℚ) ^ 2)⁻¹) ≤ 4 / 3 * (1 - 1 / (4 * (N : ℚ) + 4)) := by
  induction N with
  | zero =>
    intro S hS
    have : S = ∅ := Finset.eq_empty_of_forall_notMem fun q hq => by have := hS q hq; omega
    subst this; norm_num
  | succ N ih =>
    intro S hS
    have hE := ih (S.erase (2 * N + 3)) (fun q hq => by
      have hq' := hS q (Finset.mem_of_mem_erase hq)
      have hne := Finset.ne_of_mem_erase hq
      obtain ⟨⟨k, hk⟩, h3, hle⟩ := hq'
      refine ⟨⟨k, hk⟩, h3, ?_⟩
      omega)
    have hpos : 0 ≤ ∏ q ∈ S.erase (2 * N + 3), (1 + ((q : ℚ) ^ 2)⁻¹) :=
      Finset.prod_nonneg fun q _ => by positivity
    have hle : ∏ q ∈ S, (1 + ((q : ℚ) ^ 2)⁻¹) ≤
        (1 + (((2 * N + 3 : ℕ) : ℚ) ^ 2)⁻¹) * ∏ q ∈ S.erase (2 * N + 3), (1 + ((q : ℚ) ^ 2)⁻¹) := by
      by_cases hm : 2 * N + 3 ∈ S
      · rw [← Finset.mul_prod_erase S (fun q : ℕ => (1 + ((q : ℚ) ^ 2)⁻¹)) hm]
      · rw [Finset.erase_eq_self.mpr hm] at hpos ⊢
        have : (0 : ℚ) ≤ (((2 * N + 3 : ℕ) : ℚ) ^ 2)⁻¹ := by positivity
        nlinarith
    calc _ ≤ _ := hle
      _ ≤ (1 + (((2 * N + 3 : ℕ) : ℚ) ^ 2)⁻¹) * (4 / 3 * (1 - 1 / (4 * (N : ℚ) + 4))) :=
          mul_le_mul_of_nonneg_left hE (by positivity)
      _ ≤ _ := step_ineq N

theorem leaf : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R2_H2_R4_H2_R2.H3 := by
  unfold OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R2_H2_R4_H2_R2.H3
  intro n hn S hS
  obtain ⟨hpos, hprod⟩ := (od_upf_iff n).mp hn
  have hn0 : n ≠ 0 := hpos.ne'
  constructor
  · have hc : ∀ p ∈ n.primeFactors, (1 + ((p : ℚ) ^ n.factorization p)⁻¹) =
        ((1 + p ^ n.factorization p : ℕ) : ℚ) / ((p ^ n.factorization p : ℕ) : ℚ) := by
      intro p hp
      have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero
      push_cast
      field_simp
      ring
    rw [Finset.prod_congr rfl hc, Finset.prod_div_distrib, ← Nat.cast_prod, ← Nat.cast_prod, hprod,
      od_ppe n hn0]
    have : (n : ℚ) ≠ 0 := by exact_mod_cast hn0
    push_cast
    field_simp
  · have hq : ∀ q ∈ S, q.Prime ∧ q ≠ 2 ∧ 2 ≤ n.factorization q := by
      intro q hqS
      obtain ⟨hqp, hq2, hqd⟩ := (hS q).mp hqS
      exact ⟨hqp, hq2, (hqp.pow_dvd_iff_le_factorization hn0).mp hqd⟩
    have h1 : ∏ q ∈ S, (1 + ((q : ℚ) ^ n.factorization q)⁻¹) ≤ ∏ q ∈ S, (1 + ((q : ℚ) ^ 2)⁻¹) := by
      apply Finset.prod_le_prod
      · intro q _; positivity
      · intro q hqS
        obtain ⟨hqp, _, he⟩ := hq q hqS
        have hq1 : (1 : ℚ) ≤ q := by exact_mod_cast hqp.one_lt.le
        have : ((q : ℚ) ^ n.factorization q)⁻¹ ≤ ((q : ℚ) ^ 2)⁻¹ :=
          inv_anti₀ (by positivity) (pow_le_pow_right₀ hq1 he)
        linarith
    have h2 := tele (S.sup id) S (fun q hqS => by
      obtain ⟨hqp, hq2, _⟩ := hq q hqS
      have hle : q ≤ S.sup id := Finset.le_sup (f := id) hqS
      have h3 : 3 ≤ q := by have := hqp.two_le; omega
      exact ⟨hqp.odd_of_ne_two hq2, h3, by omega⟩)
    have h3 : (4 : ℚ) / 3 * (1 - 1 / (4 * ((S.sup id : ℕ) : ℚ) + 4)) ≤ 4 / 3 := by
      have : (0 : ℚ) ≤ 1 / (4 * ((S.sup id : ℕ) : ℚ) + 4) := by positivity
      linarith
    linarith

end UP_Erdos1052_erdos_1052_R1_H2_R1_H1_R2_H2_R4_H2_R2_H3

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R2_H2_R4_H2_R2.H3 := UP_Erdos1052_erdos_1052_R1_H2_R1_H1_R2_H2_R4_H2_R2_H3.leaf
