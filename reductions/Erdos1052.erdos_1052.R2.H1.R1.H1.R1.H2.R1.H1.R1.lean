import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R1_H2_R1

/-! A second copy of an odd seed prime comes from the seed itself or from a distinct
odd prime power. In the first case, stripping the prime from the exponent or applying
the base-two Wieferich condition gives a smaller exponent to inspect. -/

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R1_H2_R1_H1_R1

/-- Removing the full power of p from a preserves the seed congruence modulo p. -/
lemma dvd_stripped_seed {a p : ℕ} (hp : p.Prime) (h : p ∣ 2 ^ a + 1) :
    p ∣ 2 ^ (ordCompl[p] a) + 1 := by
  let : Fact p.Prime := ⟨hp⟩
  have hs : ordCompl[p] a * p ^ a.factorization p = a := by
    rw [mul_comm]
    exact Nat.ordProj_mul_ordCompl_eq_self a p
  have hh := (ZMod.natCast_eq_zero_iff _ _).mpr h
  rw [← hs, pow_mul] at hh
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  simpa only [Nat.cast_add, Nat.cast_one, Nat.cast_pow, Nat.cast_ofNat,
    ZMod.pow_card_pow] using hh

/-- If p does not divide a, a square in the seed persists in the shorter Fermat exponent. -/
lemma square_dvd_compressed {a p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (ha : a ≠ 0) (hpa : ¬ p ∣ a) (hs : p ^ 2 ∣ 2 ^ a + 1) :
    p ^ 2 ∣ 2 ^ Nat.gcd (2 * a) (p - 1) - 1 := by
  have hseed := (hp.pow_dvd_iff_le_factorization (by positivity)).mp hs
  have hbound := OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R1_H2_R1.seed_valuation_bound hp hp2 ha
  rw [Nat.factorization_eq_zero_of_not_dvd hpa, add_zero] at hbound
  have hbase : 1 < (2 : ℕ) ^ (p - 1) := Nat.one_lt_pow (by have := hp.two_le; omega) (by decide)
  have hfermat := (hp.pow_dvd_iff_le_factorization (by omega : 2 ^ (p - 1) - 1 ≠ 0)).mpr
    (hseed.trans hbound)
  have hdiv : 2 ^ a + 1 ∣ 2 ^ (2 * a) - 1 := by
    refine ⟨2 ^ a - 1, ?_⟩
    rw [mul_comm 2 a, pow_mul]
    simpa [Nat.mul_comm] using Nat.pow_two_sub_pow_two (2 ^ a) 1
  rw [← Nat.pow_sub_one_gcd_pow_sub_one]
  exact Nat.dvd_gcd (hs.trans hdiv) hfermat

/-- A repeated prime occurring once in the seed receives a further copy from another odd prime. -/
lemma exists_odd_donor {n p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hp : p ∈ n.primeFactors) (hp2 : p ≠ 2) (hrep : n.factorization p ≠ 1)
    (hseed : (2 ^ n.factorization 2 + 1).factorization p = 1)
    (h2 : 2 ∈ n.primeFactors) :
    ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ p ∧ p ∣ 1 + q ^ n.factorization q := by
  let s := 2 ^ n.factorization 2 + 1
  let Q := ∏ q ∈ n.primeFactors.erase 2, (1 + q ^ n.factorization q)
  have hprime := Nat.prime_of_mem_primeFactors hp
  obtain ⟨hpos, hsum⟩ := OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_of_isUnitaryPerfect hn
  rw [OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_eq_prod hpos.ne'] at hsum
  have hbal : s * Q = 2 * n := by
    simpa only [s, Q, add_comm (2 ^ n.factorization 2) 1,
      Finset.mul_prod_erase _ (fun q => 1 + q ^ n.factorization q) h2] using hsum
  have hQ : Q ≠ 0 := Finset.prod_ne_zero_iff.mpr fun q _ => by dsimp; positivity
  have he := congrArg (fun t : ℕ => t.factorization p) hbal
  have hs : s ≠ 0 := by dsimp [s]; positivity
  simp only [Nat.factorization_mul hs hQ, Nat.factorization_mul (by decide : 2 ≠ 0) hpos.ne',
    Finsupp.add_apply, Nat.prime_two.factorization, Finsupp.single_apply,
    Ne.symm hp2, if_false, zero_add] at he
  change s.factorization p = 1 at hseed
  have hd : p ∣ Q := (hprime.dvd_iff_one_le_factorization hQ).mpr (by omega)
  obtain ⟨q, hq, hdq⟩ := (hprime.prime.dvd_finsetProd_iff _).mp hd
  obtain ⟨hq2, hqn⟩ := Finset.mem_erase.mp hq
  refine ⟨q, hqn, hq2, ?_, hdq⟩
  rintro rfl
  have hdself : q ∣ q ^ n.factorization q :=
    dvd_pow_self _ (Finsupp.mem_support_iff.mp hqn)
  exact hprime.not_dvd_one ((Nat.dvd_add_iff_left hdself).mpr hdq)

/-- Bound common primes of the exponent and the seed with all copies of that prime
removed from the exponent. -/
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    4 ≤ (n.primeFactors.filter (fun q => q ≠ 2 ∧ n.factorization q = 1)).card →
    ∀ p : ℕ, p.Prime → p ≠ 2 → p ∣ n.factorization 2 →
      p ∣ 2 ^ (ordCompl[p] (n.factorization 2)) + 1 → p ≤ A

/-- Bound the common exponent when a square persists in the Fermat congruence. -/
def H2 : Prop :=
  ∃ D : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    4 ≤ (n.primeFactors.filter (fun q => q ≠ 2 ∧ n.factorization q = 1)).card →
    ∀ p : ℕ, p.Prime → p ≠ 2 → ¬ p ∣ n.factorization 2 →
      p ∣ 2 ^ n.factorization 2 + 1 →
      let d := Nat.gcd (2 * n.factorization 2) (p - 1)
      p ^ 2 ∣ 2 ^ d - 1 → d ≤ D

/-- Bound a prime shared by a single copy in the seed and an individual odd donor. -/
def H3 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    4 ≤ (n.primeFactors.filter (fun q => q ≠ 2 ∧ n.factorization q = 1)).card →
    ∀ q ∈ n.primeFactors, q ≠ 2 → ∀ p : ℕ, p.Prime → p ≠ 2 → q ≠ p →
      (2 ^ n.factorization 2 + 1).factorization p = 1 → p ∣ 1 + q ^ n.factorization q → p ≤ B

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R1_H2_R1.H1 := by
  rintro ⟨A, hA⟩ ⟨D, hD⟩ ⟨B, hB⟩
  refine ⟨max A (max (Nat.sqrt (2 ^ D - 1)) B), ?_⟩
  intro n hn hfour p hp hp2 hrep hseed
  have hprime := Nat.prime_of_mem_primeFactors hp
  let a := n.factorization 2
  change p ∣ 2 ^ a + 1 at hseed
  have ha : a ≠ 0 := by
    rintro hz
    have htwo : p ∣ 2 := by simpa [hz] using hseed
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hprime Nat.prime_two).mp htwo)
  by_cases hsq : p ^ 2 ∣ 2 ^ a + 1
  · by_cases hpa : p ∣ a
    · exact (hA n hn hfour p hprime hp2 hpa (dvd_stripped_seed hprime hseed)).trans (le_max_left _ _)
    · let d := Nat.gcd (2 * a) (p - 1)
      have hcompressed : p ^ 2 ∣ 2 ^ d - 1 := square_dvd_compressed hprime hp2 ha hpa hsq
      have hsmall : d ≤ D := hD n hn hfour p hprime hp2 hpa hseed hcompressed
      have hdpos : 0 < d := Nat.gcd_pos_of_pos_left _ (Nat.mul_pos (by decide) (Nat.pos_of_ne_zero ha))
      have ht : 1 < (2 : ℕ) ^ d := Nat.one_lt_pow hdpos.ne' (by decide)
      have hle := Nat.le_of_dvd (by omega : 0 < 2 ^ d - 1) hcompressed
      have hpow := Nat.pow_le_pow_right (by decide : 0 < 2) hsmall
      have hp_le : p ≤ Nat.sqrt (2 ^ D - 1) := Nat.le_sqrt'.mpr (hle.trans (Nat.sub_le_sub_right hpow 1))
      exact hp_le.trans ((le_max_left _ _).trans (le_max_right _ _))
  · have hval := (hprime.dvd_iff_one_le_factorization (by positivity)).mp hseed
    have hlt := mt (hprime.pow_dvd_iff_le_factorization (by positivity)).mpr hsq
    have hone : (2 ^ a + 1).factorization p = 1 := by omega
    obtain ⟨q, hq, hq2, hqp, hd⟩ := exists_odd_donor hn hp hp2 hrep hone
      (Finsupp.mem_support_iff.mpr ha)
    exact (hB n hn hfour q hq hq2 p hprime hp2 hqp hone hd).trans
      ((le_max_right _ _).trans (le_max_right _ _))

end OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R1_H2_R1_H1_R1
