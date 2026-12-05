import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R4_H3_R1_H3_R1

/-!
# Proof of `Erdos1052.erdos_1052.R2.H1.R2.H1.R4.H3.R1.H3.R1.H2`

Establishes `n.primeFactors.card ≤ n.factorization 2 + 2` for every unitary perfect
number `n`, via the multiplicative unitary-divisor sum identity
`∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n`.
-/

open scoped BigOperators

private lemma prod_primeFactors_pow_factorization {m : ℕ} (hm : m ≠ 0) :
    ∏ p ∈ m.primeFactors, p ^ m.factorization p = m := by
  have h := Nat.prod_factorization_pow_eq_self hm
  simpa [Finsupp.prod, Nat.support_factorization] using h

private lemma prime_dvd_prod_pow_iff {n : ℕ} (S : Finset ℕ) (hS : S ⊆ n.primeFactors)
    {p : ℕ} (hp : p.Prime) :
    p ∣ (∏ q ∈ S, q ^ n.factorization q) ↔ p ∈ S := by
  constructor
  · intro hd
    obtain ⟨q, hqS, hpq⟩ := (hp.prime.dvd_finsetProd_iff _).mp hd
    have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors (hS hqS)
    have hpq' : p ∣ q := hp.dvd_of_dvd_pow hpq
    have hpeq : p = q := (Nat.prime_dvd_prime_iff_eq hp hq_prime).mp hpq'
    rwa [hpeq]
  · intro hpS
    have hmem : p ∈ n.primeFactors := hS hpS
    have hpos : 0 < n.factorization p := by
      have hne : n.factorization p ≠ 0 := by
        rwa [← Finsupp.mem_support_iff, Nat.support_factorization]
      omega
    have h1 : p ∣ p ^ n.factorization p := dvd_pow_self p (by omega)
    exact h1.trans (Finset.dvd_prod_of_mem (fun q => q ^ n.factorization q) hpS)

private lemma unitary_prod_eq_two_mul {n : ℕ} (hup : Erdos1052.IsUnitaryPerfect n) :
    ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n := by
  rcases hup with ⟨hsum, hpos⟩
  have hn0 : n ≠ 0 := Nat.ne_of_gt hpos
  let U : Finset ℕ := insert n (Erdos1052.properUnitaryDivisors n)
  have hnotmem : n ∉ Erdos1052.properUnitaryDivisors n := by
    simp [Erdos1052.properUnitaryDivisors]
  have hsumU : ∑ d ∈ U, d = 2 * n := by
    rw [Finset.sum_insert hnotmem, hsum]
    omega
  have hmemU : ∀ d : ℕ, d ∈ U ↔ d ∣ n ∧ d.Coprime (n / d) := by
    intro d
    simp only [U, Finset.mem_insert, Erdos1052.properUnitaryDivisors, Finset.mem_filter,
      Finset.mem_Ico]
    constructor
    · rintro (rfl | ⟨_, hd, hcop⟩)
      · exact ⟨dvd_refl _, by rw [Nat.div_self hpos]; exact Nat.coprime_one_right _⟩
      · exact ⟨hd, hcop⟩
    · rintro ⟨hd, hcop⟩
      have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hd hpos
      have hdle : d ≤ n := Nat.le_of_dvd hpos hd
      rcases lt_or_eq_of_le hdle with hlt | rfl
      · exact Or.inr ⟨⟨hdpos, hlt⟩, hd, hcop⟩
      · exact Or.inl rfl
  rw [← hsumU, Finset.prod_one_add]
  refine Finset.sum_nbij (fun S => ∏ p ∈ S, p ^ n.factorization p) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro S hS
    rw [Finset.mem_powerset] at hS
    rw [hmemU]
    let d := ∏ p ∈ S, p ^ n.factorization p
    let e := ∏ p ∈ n.primeFactors \ S, p ^ n.factorization p
    have hmul : d * e = n := by
      dsimp only [d, e]
      rw [mul_comm, Finset.prod_sdiff hS]
      exact prod_primeFactors_pow_factorization hn0
    have hdpos : 0 < d := by
      rcases Nat.eq_zero_or_pos d with hd0 | hdp
      · rw [hd0, zero_mul] at hmul; exact absurd hmul.symm hn0
      · exact hdp
    have hdvd : d ∣ n := ⟨e, hmul.symm⟩
    have hdiv : n / d = e := by
      rw [← hmul, Nat.mul_div_cancel_left e hdpos]
    refine ⟨hdvd, ?_⟩
    rw [hdiv]
    refine Nat.Coprime.prod_left fun p hp => Nat.Coprime.prod_right fun q hq => ?_
    have hpp : p.Prime := Nat.prime_of_mem_primeFactors (hS hp)
    have hqp : q.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp hq).1
    have hne : p ≠ q := by
      intro hEq
      subst hEq
      exact (Finset.mem_sdiff.mp hq).2 hp
    exact ((Nat.coprime_primes hpp hqp).mpr hne).pow _ _
  · intro S₁ hS₁ S₂ hS₂ heq
    rw [Finset.mem_coe, Finset.mem_powerset] at hS₁ hS₂
    dsimp only at heq
    ext p
    by_cases hp : p.Prime
    · rw [← prime_dvd_prod_pow_iff S₁ hS₁ hp, heq, prime_dvd_prod_pow_iff S₂ hS₂ hp]
    · constructor
      · intro h; exact absurd (Nat.prime_of_mem_primeFactors (hS₁ h)) hp
      · intro h; exact absurd (Nat.prime_of_mem_primeFactors (hS₂ h)) hp
  · intro d hd
    rw [Finset.mem_coe, hmemU] at hd
    rcases hd with ⟨hdvd, hcop⟩
    have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hdvd hpos
    have hd0 : d ≠ 0 := Nat.ne_of_gt hdpos
    have hnd0 : n / d ≠ 0 := by
      intro h0
      have := Nat.mul_div_cancel' hdvd
      rw [h0, mul_zero] at this
      exact hn0 this.symm
    refine ⟨d.primeFactors, ?_, ?_⟩
    · rw [Finset.mem_coe, Finset.mem_powerset]
      exact Nat.primeFactors_mono hdvd hn0
    · have hfac : ∀ p ∈ d.primeFactors, n.factorization p = d.factorization p := by
        intro p hp
        have hpd : p ∣ d := Nat.dvd_of_mem_primeFactors hp
        have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
        have hnotdvd : ¬ p ∣ n / d := fun h =>
          hpp.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hpd h)
        have hmul : d * (n / d) = n := Nat.mul_div_cancel' hdvd
        rw [← hmul, Nat.factorization_mul hd0 hnd0, Finsupp.add_apply,
          Nat.factorization_eq_zero_of_not_dvd hnotdvd, add_zero]
      dsimp only
      rw [Finset.prod_congr rfl (fun p hp => by rw [hfac p hp])]
      exact prod_primeFactors_pow_factorization hd0

theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R4_H3_R1_H3_R1.H2 := by
  intro n hup
  have hn0 : n ≠ 0 := Nat.ne_of_gt hup.2
  have hprod := unitary_prod_eq_two_mul hup
  have hfac_eq := congrArg (fun m : ℕ => m.factorization 2) hprod
  have hrhs : (2 * n).factorization 2 = n.factorization 2 + 1 := by
    rw [Nat.factorization_mul (by decide) hn0, Finsupp.add_apply,
      Nat.Prime.factorization_self Nat.prime_two, add_comm]
  have hlhs : (∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p)).factorization 2 =
      ∑ p ∈ n.primeFactors, (1 + p ^ n.factorization p).factorization 2 := by
    rw [Nat.factorization_prod (fun p _ => (Nat.add_pos_left one_pos _).ne'),
      Finsupp.finsetSum_apply]
  rw [hlhs, hrhs] at hfac_eq
  have herase : (n.primeFactors.erase 2).card ≤ n.factorization 2 + 1 := by
    calc (n.primeFactors.erase 2).card
        = ∑ _p ∈ n.primeFactors.erase 2, 1 := by simp
      _ ≤ ∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2 := by
          refine Finset.sum_le_sum fun p hp => ?_
          have hpe := Finset.mem_erase.mp hp
          have hpp : p.Prime := Nat.prime_of_mem_primeFactors hpe.2
          have hp_odd : p % 2 = 1 := by
            have hnd : ¬ 2 ∣ p := fun h =>
              hpe.1 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hpp).mp h).symm
            omega
          have hpe_odd : p ^ n.factorization p % 2 = 1 := by
            rw [Nat.pow_mod, hp_odd, one_pow]
            rfl
          have h2d : 2 ∣ 1 + p ^ n.factorization p := by omega
          exact Nat.prime_two.factorization_pos_of_dvd (Nat.add_pos_left one_pos _).ne' h2d
      _ ≤ ∑ p ∈ n.primeFactors, (1 + p ^ n.factorization p).factorization 2 :=
          Finset.sum_le_sum_of_subset (Finset.erase_subset 2 n.primeFactors)
      _ = n.factorization 2 + 1 := hfac_eq
  have hcard : n.primeFactors.card ≤ (n.primeFactors.erase 2).card + 1 := by
    by_cases h2 : 2 ∈ n.primeFactors
    · rw [Finset.card_erase_add_one h2]
    · rw [Finset.erase_eq_of_notMem h2]
      exact Nat.le_succ _
  omega
