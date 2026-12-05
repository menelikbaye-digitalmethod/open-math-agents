import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R3_H1_R3

-- Step Erdos1052.erdos_1052.R1.H2.R1.H2.R3.H1.R3.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R1.H2.R1.H2.R3.H1.R3
-- Credit: @trnorga
-- H1 := ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 4 ≤ padicValNat 2 n → n.factorization 3 = 1 →     ((1 : ℚ) + ((2 : ℚ) ^ padicValNat 2 n)⁻¹) * (4 / 3 : ℚ) *       (∏ p ∈ (n.primeFactors.erase 2).erase 3, (1 + ((p : ℚ) ^ n.factorization p)⁻¹)) = 2 ∧     (24 / 17 : ℚ) ≤ ∏ p ∈ (n.primeFactors.erase 2).erase 3, (1 + ((p : ℚ) ^ n.factorization p)⁻¹)

/-! Unitary divisibility bookkeeping: the unitary divisor sum of `n` is the product of the
prime-power successors, so unitary perfection gives `∏ (1 + p ^ e_p) = 2 * n`. -/

theorem us4_sum_all (n : ℕ) (hn : 0 < n) :
    ∑ d ∈ n.divisors.filter (fun d => d.Coprime (n / d)), d
      = (∑ i ∈ Erdos1052.properUnitaryDivisors n, i) + n := by
  have hset : n.divisors.filter (fun d => d.Coprime (n / d))
      = insert n (Erdos1052.properUnitaryDivisors n) := by
    ext d
    simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_insert,
      Erdos1052.properUnitaryDivisors, Finset.mem_Ico]
    constructor
    · rintro ⟨⟨hd, -⟩, hc⟩
      rcases (Nat.le_of_dvd hn hd).lt_or_eq with h | h
      · right; exact ⟨⟨Nat.pos_of_dvd_of_pos hd hn, h⟩, hd, hc⟩
      · left; exact h
    · rintro (rfl | ⟨⟨_, _⟩, hd, hc⟩)
      · refine ⟨⟨dvd_rfl, hn.ne'⟩, ?_⟩
        rw [Nat.div_self hn]; exact Nat.coprime_one_right _
      · exact ⟨⟨hd, hn.ne'⟩, hc⟩
  rw [hset, Finset.sum_insert, add_comm]
  simp [Erdos1052.properUnitaryDivisors]

theorem us4_prod_ne_zero (n : ℕ) (T : Finset ℕ) (hT : T ⊆ n.primeFactors) :
    (∏ p ∈ T, p ^ n.factorization p) ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun _ hp =>
    pow_ne_zero _ (Nat.mem_primeFactors.1 (hT hp)).1.ne_zero

theorem us4_sub_mem (n : ℕ) (hn : 0 < n) (T : Finset ℕ) (hT : T ⊆ n.primeFactors) :
    (∏ p ∈ T, p ^ n.factorization p) ∈ n.divisors.filter (fun d => d.Coprime (n / d)) := by
  have hn' : (∏ p ∈ n.primeFactors \ T, p ^ n.factorization p)
      * (∏ p ∈ T, p ^ n.factorization p) = n := by
    rw [Finset.prod_sdiff hT]
    exact (Nat.prod_primeFactors_pow_factorization hn.ne').symm
  have hd0 : 0 < ∏ p ∈ T, p ^ n.factorization p :=
      Nat.pos_of_ne_zero (us4_prod_ne_zero n T hT)
  have hdiv : n / (∏ p ∈ T, p ^ n.factorization p)
      = ∏ p ∈ n.primeFactors \ T, p ^ n.factorization p :=
    Nat.div_eq_of_eq_mul_left hd0 hn'.symm
  simp only [Finset.mem_filter, Nat.mem_divisors]
  refine ⟨⟨Dvd.intro_left _ hn', hn.ne'⟩, ?_⟩
  rw [hdiv]
  apply Nat.Coprime.prod_left
  intro p hp
  apply Nat.Coprime.prod_right
  intro q hq
  rw [Finset.mem_sdiff] at hq
  have hpP := (Nat.mem_primeFactors.1 (hT hp)).1
  have hqP := (Nat.mem_primeFactors.1 hq.1).1
  apply Nat.Coprime.pow
  rw [Nat.coprime_primes hpP hqP]
  rintro rfl
  exact hq.2 hp

theorem us4_fact_ne (n p : ℕ) (hp : p ∈ n.primeFactors) : n.factorization p ≠ 0 := by
  have h := Nat.mem_primeFactors.1 hp
  exact (Nat.Prime.factorization_pos_of_dvd h.1 h.2.2 h.2.1).ne'

theorem us4_pf_prod (n : ℕ) (T : Finset ℕ) (hT : T ⊆ n.primeFactors) :
    (∏ p ∈ T, p ^ n.factorization p).primeFactors = T := by
  ext p
  rw [Nat.mem_primeFactors]
  constructor
  · rintro ⟨hp, hdvd, -⟩
    obtain ⟨q, hq, hpq⟩ := (Prime.dvd_finsetProd_iff hp.prime _).1 hdvd
    have hqP := (Nat.mem_primeFactors.1 (hT hq)).1
    rw [(Nat.prime_dvd_prime_iff_eq hp hqP).1 (hp.dvd_of_dvd_pow hpq)]
    exact hq
  · intro hp
    have hpP := Nat.mem_primeFactors.1 (hT hp)
    refine ⟨hpP.1, ?_, us4_prod_ne_zero n T hT⟩
    exact dvd_trans (dvd_pow_self p (us4_fact_ne n p (hT hp)))
      (Finset.dvd_prod_of_mem _ hp)

theorem us4_right_inv (n : ℕ) (hn : 0 < n) (d : ℕ)
    (hd : d ∈ n.divisors.filter (fun d => d.Coprime (n / d))) :
    ∏ p ∈ d.primeFactors, p ^ n.factorization p = d := by
  simp only [Finset.mem_filter, Nat.mem_divisors] at hd
  obtain ⟨⟨hd, -⟩, hc⟩ := hd
  have hd0 : d ≠ 0 := ne_zero_of_dvd_ne_zero hn.ne' hd
  have hq0 : n / d ≠ 0 := (Nat.div_pos (Nat.le_of_dvd hn hd) (Nat.pos_of_ne_zero hd0)).ne'
  conv_rhs => rw [Nat.prod_primeFactors_pow_factorization hd0]
  apply Finset.prod_congr rfl
  intro p hp
  have hp' := Nat.mem_primeFactors.1 hp
  have hnd : n = d * (n / d) := (Nat.mul_div_cancel' hd).symm
  have hz : (n / d).factorization p = 0 := by
    apply Nat.factorization_eq_zero_of_not_dvd
    intro h
    have := Nat.dvd_gcd hp'.2.1 h
    rw [Nat.Coprime.gcd_eq_one hc] at this
    exact hp'.1.not_dvd_one this
  have h2 : n.factorization p = d.factorization p := by
    conv_lhs => rw [hnd]
    rw [Nat.factorization_mul hd0 hq0, Finsupp.add_apply, hz, add_zero]
  rw [h2]

theorem us4_sum_eq_prod (n : ℕ) (hn : 0 < n) :
    ∑ d ∈ n.divisors.filter (fun d => d.Coprime (n / d)), d
      = ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) := by
  rw [Finset.prod_one_add]
  symm
  apply Finset.sum_nbij' (fun T => ∏ p ∈ T, p ^ n.factorization p) (fun d => d.primeFactors)
  · intro T hT
    rw [Finset.mem_powerset] at hT
    exact us4_sub_mem n hn T hT
  · intro d hd
    simp only [Finset.mem_filter, Nat.mem_divisors] at hd
    rw [Finset.mem_powerset]
    exact Nat.primeFactors_mono hd.1.1 hn.ne'
  · intro T hT
    rw [Finset.mem_powerset] at hT
    exact us4_pf_prod n T hT
  · intro d hd
    exact us4_right_inv n hn d hd
  · intro T _
    rfl

theorem us4_formula (n : ℕ) (h : Erdos1052.IsUnitaryPerfect n) :
    ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n := by
  rw [← us4_sum_eq_prod n h.2, us4_sum_all n h.2, h.1]
  ring

/-! Pure rational algebra: once the split abundancy identity is known, the value at `2` and `3`
forces the odd tail, and `a ≥ 4` gives the `24 / 17` bound. -/

theorem us4_arith {a : ℕ} {Qint Qpow Qrat : ℚ} (hQpow : Qpow ≠ 0)
    (hQrat : Qrat = Qint / Qpow)
    (h1 : ((1 : ℚ) + (2 : ℚ) ^ a) * 4 * Qint = 2 * ((2 : ℚ) ^ a * 3 * Qpow))
    (ha : 4 ≤ a) :
    ((1 : ℚ) + ((2 : ℚ) ^ a)⁻¹) * (4 / 3) * Qrat = 2 ∧ (24 / 17 : ℚ) ≤ Qrat := by
  have h2a : (0 : ℚ) < (2 : ℚ) ^ a := pow_pos (by norm_num) a
  have hden : (0 : ℚ) < 4 * (1 + (2 : ℚ) ^ a) := by positivity
  have hQint : Qint = 6 * (2 : ℚ) ^ a * Qpow / (4 * (1 + (2 : ℚ) ^ a)) := by
    rw [eq_div_iff hden.ne']
    nlinarith [h1]
  have hform : Qrat = 6 * (2 : ℚ) ^ a / (4 * (1 + (2 : ℚ) ^ a)) := by
    rw [hQrat, hQint]
    field_simp
  constructor
  · rw [hform]
    have ht : ((2 : ℚ) ^ a) ≠ 0 := h2a.ne'
    have ht1 : (1 + (2 : ℚ) ^ a) ≠ 0 := by positivity
    field_simp
    ring
  · rw [hform, le_div_iff₀ hden]
    have h16 : (16 : ℚ) ≤ (2 : ℚ) ^ a := by
      have hnat : (16 : ℕ) ≤ 2 ^ a := by
        simpa using Nat.pow_le_pow_right (show 0 < 2 by norm_num) ha
      exact_mod_cast hnat
    linarith

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R3_H1_R3.H1 := by
  intro n hn ha4 h3f
  obtain ⟨hsum, hnpos⟩ := hn
  generalize ha : padicValNat 2 n = a
  have ha4' : 4 ≤ a := ha ▸ ha4
  have h2fac : n.factorization 2 = a := by
    have h := Nat.factorization_def n Nat.prime_two
    rw [ha] at h
    exact h
  have h3dvd : 3 ∣ n := by
    by_contra h
    have hz := Nat.factorization_eq_zero_of_not_dvd h
    omega
  have h2mem : 2 ∈ n.primeFactors := by
    rw [Nat.mem_primeFactors]
    exact ⟨Nat.prime_two, Nat.dvd_of_factorization_pos (by rw [h2fac]; omega), hnpos.ne'⟩
  have h3mem : 3 ∈ n.primeFactors := by
    rw [Nat.mem_primeFactors]
    exact ⟨by norm_num, h3dvd, hnpos.ne'⟩
  have h3mem' : 3 ∈ n.primeFactors.erase 2 := by
    rw [Finset.mem_erase]
    exact ⟨by norm_num, h3mem⟩
  have hpf : n.primeFactors = insert 2 (insert 3 ((n.primeFactors.erase 2).erase 3)) := by
    simp [Finset.insert_erase h3mem', Finset.insert_erase h2mem]
  have h2not : 2 ∉ insert 3 ((n.primeFactors.erase 2).erase 3) := by simp
  have h3not : 3 ∉ (n.primeFactors.erase 2).erase 3 := by simp
  have hprod : ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n :=
    us4_formula n ⟨hsum, hnpos⟩
  have hL : ∏ p ∈ n.primeFactors, p ^ n.factorization p
      = 2 ^ a * (3 ^ 1 * ∏ p ∈ (n.primeFactors.erase 2).erase 3, p ^ n.factorization p) := by
    rw [hpf, Finset.prod_insert h2not, Finset.prod_insert h3not]
    simp [h2fac, h3f]
  have hnprod : n = 2 ^ a * (3 ^ 1 * ∏ p ∈ (n.primeFactors.erase 2).erase 3, p ^ n.factorization p) := by
    have hfac : n = ∏ p ∈ n.primeFactors, p ^ n.factorization p :=
      Nat.prod_primeFactors_pow_factorization hnpos.ne'
    exact hfac.trans hL
  have hQprod : (∏ p ∈ n.primeFactors, ((1 : ℚ) + (p : ℚ) ^ n.factorization p)) = 2 * (n : ℚ) := by
    have hcast : ((∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) : ℕ) : ℚ) = ((2 * n : ℕ) : ℚ) := by
      rw [hprod]
    simpa using hcast
  have hQn : (n : ℚ) = (2 : ℚ) ^ a *
      (3 ^ 1 * ∏ p ∈ (n.primeFactors.erase 2).erase 3, ((p : ℚ) ^ n.factorization p)) := by
    have h := congrArg (fun m : ℕ => (m : ℚ)) hnprod
    simpa using h
  have hB : (n : ℚ) = (2 : ℚ) ^ a * 3 *
      (∏ p ∈ (n.primeFactors.erase 2).erase 3, ((p : ℚ) ^ n.factorization p)) := by
    rw [hQn]
    ring
  have hsplit : (∏ p ∈ n.primeFactors, ((1 : ℚ) + (p : ℚ) ^ n.factorization p))
      = ((1 : ℚ) + (2 : ℚ) ^ a) * (1 + (3 : ℚ) ^ 1) *
        (∏ p ∈ (n.primeFactors.erase 2).erase 3, ((1 : ℚ) + (p : ℚ) ^ n.factorization p)) := by
    rw [hpf, Finset.prod_insert h2not, Finset.prod_insert h3not]
    simp [h2fac, h3f]
    ring
  have hA : ((1 : ℚ) + (2 : ℚ) ^ a) * 4 *
      (∏ p ∈ (n.primeFactors.erase 2).erase 3, ((1 : ℚ) + (p : ℚ) ^ n.factorization p))
      = 2 * (n : ℚ) := by
    have h := hsplit.symm.trans hQprod
    rw [show ((1 : ℚ) + (3 : ℚ) ^ 1) = 4 by norm_num] at h
    exact h
  have h1 : ((1 : ℚ) + (2 : ℚ) ^ a) * 4 *
      (∏ p ∈ (n.primeFactors.erase 2).erase 3, ((1 : ℚ) + (p : ℚ) ^ n.factorization p))
      = 2 * ((2 : ℚ) ^ a * 3 *
        (∏ p ∈ (n.primeFactors.erase 2).erase 3, ((p : ℚ) ^ n.factorization p))) := by
    rw [hA, hB]
  have hQpow0 : (∏ p ∈ (n.primeFactors.erase 2).erase 3, ((p : ℚ) ^ n.factorization p)) ≠ 0 := by
    apply Finset.prod_ne_zero_iff.2
    intro p hp
    have hpp : p ∈ n.primeFactors := by
      simp only [Finset.mem_erase] at hp
      exact hp.2.2
    have hpn : (p : ℚ) ≠ 0 := by
      have h := (Nat.mem_primeFactors.1 hpp).1.ne_zero
      exact_mod_cast h
    exact pow_ne_zero _ hpn
  have hQrat_eq : (∏ p ∈ (n.primeFactors.erase 2).erase 3, ((1 : ℚ) + ((p : ℚ) ^ n.factorization p)⁻¹))
      = (∏ p ∈ (n.primeFactors.erase 2).erase 3, ((1 : ℚ) + (p : ℚ) ^ n.factorization p))
        / (∏ p ∈ (n.primeFactors.erase 2).erase 3, ((p : ℚ) ^ n.factorization p)) := by
    rw [← Finset.prod_div_distrib]
    apply Finset.prod_congr rfl
    intro p hp
    have hpp : p ∈ n.primeFactors := by
      simp only [Finset.mem_erase] at hp
      exact hp.2.2
    have hpn : (p : ℚ) ≠ 0 := by
      have h := (Nat.mem_primeFactors.1 hpp).1.ne_zero
      exact_mod_cast h
    rw [add_div, div_self (pow_ne_zero _ hpn)]
    ring
  exact us4_arith hQpow0 hQrat_eq h1 ha4'
