import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R1_H2_R2_H3_R1

/-! Shared prime powers in the binary seed and the exponent.

The exact seed valuation and the primitive layer witness are the inherited
results of @cbastean.
-/

namespace OMA.Erdos1052SeedSharedPower

/-- All divisors of the binary seed are odd when the exponent is positive. -/
theorem ne_two_of_dvd_binary_seed {p a : ℕ} (ha : 0 < a) (hs : p ∣ 2 ^ a + 1) : p ≠ 2 := by
  rintro rfl
  have hTwo : 2 ∣ (2 : ℕ) ^ a := dvd_pow_self 2 ha.ne'
  exact (by decide : ¬ (2 : ℕ) ∣ 1) ((Nat.dvd_add_iff_right hTwo).mpr hs)

/-- The extra prime-power factor in the seed divides `2^(p-1) - 1` by the
exact valuation from Fermat's little theorem and lifting the exponent. -/
theorem seed_prime_power_le {p a : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hs : p ∣ 2 ^ a + 1) :
    p ^ (2 ^ a + 1).factorization p ≤ p ^ a.factorization p * 2 ^ (p - 1) := by
  have hp1 : 0 < p - 1 := by have := hp.two_le; omega
  have hPow : 1 < (2 : ℕ) ^ (p - 1) := Nat.one_lt_pow hp1.ne' (by decide)
  have hFermat : p ^ ((2 : ℕ) ^ (p - 1) - 1).factorization p ≤ 2 ^ (p - 1) - 1 :=
    Nat.le_of_dvd (by omega) (Nat.ordProj_dvd _ p)
  calc
    _ = p ^ a.factorization p * p ^ (2 ^ (p - 1) - 1).factorization p := by
      rw [SeedFermatExact.valuation hp hp2 hs, pow_add]
      exact Nat.mul_comm _ _
    _ ≤ _ := Nat.mul_le_mul_left _ (hFermat.trans (Nat.sub_le _ _))

/-- A primitive prime in the top odd-prime layer witnesses at least the full
exponent prime power in the shared-power expression. -/
theorem exists_seed_overlap_ge_exponent {p a : ℕ} (ha : 3 < a) (hp : p.Prime)
    (hp2 : p ≠ 2) (hs : p ∣ 2 ^ a + 1) (hpa : p ∣ a) :
    ∃ q ∈ (2 ^ a + 1).primeFactors, p ∣ q - 1 ∧
      p ^ a.factorization p ≤ p ^ min ((2 ^ a + 1).factorization p) ((q - 1).factorization p) := by
  have ha0 : a ≠ 0 := by omega
  have hpos := hp.factorization_pos_of_dvd ha0 hpa
  obtain ⟨t, ht⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
  have hdiv : p ^ (t + 1) ∣ a := by simpa only [ht] using (Nat.ordProj_dvd a p)
  obtain ⟨q, hq, hd⟩ := SeedTower.prime_power_witness ha hp (hp.odd_of_ne_two hp2) hdiv
  have hqPrime := Nat.prime_of_mem_primeFactors hq
  have hq0 : q - 1 ≠ 0 := by have := hqPrime.two_le; omega
  have hqd : p ^ a.factorization p ∣ q - 1 := by simpa only [ht] using hd
  have hqVal := (hp.pow_dvd_iff_le_factorization hq0).mp hqd
  have hsVal : a.factorization p ≤ (2 ^ a + 1).factorization p := by
    rw [SeedFermatExact.valuation hp hp2 hs]
    omega
  exact ⟨q, hq, (dvd_pow_self p hpos.ne').trans hqd,
    Nat.pow_le_pow_right hp.pos (le_min hsVal hqVal)⟩

end OMA.Erdos1052SeedSharedPower

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1

/-- A uniform bound on the primes occurring in both the repeated seed and the exponent. -/
def H1 : Prop := ∃ P : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 0 < padicValNat 2 n →
    2 ^ padicValNat 2 n + 1 ∣ n / 2 ^ padicValNat 2 n →
    4 ≤ (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)).card →
    ∀ p : ℕ, p.Prime → p ^ 2 ∣ 2 ^ n.factorization 2 + 1 → p ∣ n.factorization 2 → p ≤ P

/-- A uniform bound on the multiplicity of a repeated seed prime in the exponent. -/
def H2 : Prop := ∃ T : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 0 < padicValNat 2 n →
    2 ^ padicValNat 2 n + 1 ∣ n / 2 ^ padicValNat 2 n →
    4 ≤ (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)).card →
    ∀ p : ℕ, p.Prime → p ^ 2 ∣ 2 ^ n.factorization 2 + 1 → p ∣ n.factorization 2 →
      (n.factorization 2).factorization p ≤ T

/-- The shared-power bound also bounds both the prime and its multiplicity in the exponent. -/
theorem bounds_of_shared_powers
    (h : OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R1_H2_R2_H3_R1.H2) : H1 ∧ H2 := by
  obtain ⟨C, hC⟩ := h
  have hLift : ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 0 < padicValNat 2 n →
      2 ^ padicValNat 2 n + 1 ∣ n / 2 ^ padicValNat 2 n →
      4 ≤ (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)).card →
      ∀ p : ℕ, p.Prime → p ^ 2 ∣ 2 ^ n.factorization 2 + 1 → p ∣ n.factorization 2 →
        p ^ (n.factorization 2).factorization p ≤ max C 3 := by
    intro n hn ha hSeedDvd hCount p hp hSquare hpA
    let a := n.factorization 2
    have haPos : 0 < a := by
      simpa only [a, Nat.factorization_def _ Nat.prime_two] using ha
    by_cases hLarge : 3 < a
    · have hpSeed : p ∣ 2 ^ a + 1 := (dvd_pow_self p (by decide : (2 : ℕ) ≠ 0)).trans hSquare
      have hp2 := OMA.Erdos1052SeedSharedPower.ne_two_of_dvd_binary_seed haPos hpSeed
      obtain ⟨q, hq, hpq, hLower⟩ :=
        OMA.Erdos1052SeedSharedPower.exists_seed_overlap_ge_exponent hLarge hp hp2 hpSeed hpA
      exact hLower.trans ((hC n hn ha hSeedDvd hCount p hp hSquare hpA q hq hpq).trans (le_max_left _ _))
    · exact (Nat.le_of_dvd haPos (Nat.ordProj_dvd a p)).trans
        ((Nat.le_of_not_gt hLarge).trans (le_max_right _ _))
  constructor
  · refine ⟨max C 3, ?_⟩
    intro n hn ha hSeedDvd hCount p hp hSquare hpA
    have hPos : 0 < n.factorization 2 := by
      simpa only [Nat.factorization_def _ Nat.prime_two] using ha
    have hExponent := hp.factorization_pos_of_dvd hPos.ne' hpA
    have hpPower : p ≤ p ^ (n.factorization 2).factorization p :=
      Nat.le_of_dvd (pow_pos hp.pos _) (dvd_pow_self p hExponent.ne')
    exact hpPower.trans (hLift n hn ha hSeedDvd hCount p hp hSquare hpA)
  · refine ⟨max C 3, ?_⟩
    intro n hn ha hSeedDvd hCount p hp hSquare hpA
    have hltTwo (j : ℕ) : j < (2 : ℕ) ^ j := by
      induction j with
      | zero => decide
      | succ j ih =>
        rw [pow_succ]
        omega
    exact (hltTwo _).le.trans ((Nat.pow_le_pow_left hp.two_le _).trans
      (hLift n hn ha hSeedDvd hCount p hp hSquare hpA))

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R1_H2_R2_H3_R1.H2 := by
  intro boundPrime boundExponent
  obtain ⟨P, hP⟩ := boundPrime
  obtain ⟨T, hT⟩ := boundExponent
  refine ⟨P ^ T * 2 ^ P, ?_⟩
  intro n hn ha hSeedDvd hCount p hp hSquare hpA q _ _
  let a := n.factorization 2
  have haPos : 0 < a := by
    simpa only [a, Nat.factorization_def _ Nat.prime_two] using ha
  have hpSeed : p ∣ 2 ^ a + 1 := (dvd_pow_self p (by decide : (2 : ℕ) ≠ 0)).trans hSquare
  have hp2 := OMA.Erdos1052SeedSharedPower.ne_two_of_dvd_binary_seed haPos hpSeed
  have hpP : p ≤ P := hP n hn ha hSeedDvd hCount p hp hSquare hpA
  have hExponent : a.factorization p ≤ T := hT n hn ha hSeedDvd hCount p hp hSquare hpA
  have hPower : p ^ a.factorization p ≤ P ^ T :=
    (Nat.pow_le_pow_left hpP _).trans (Nat.pow_le_pow_right (hp.pos.trans_le hpP) hExponent)
  have hBase : 2 ^ (p - 1) ≤ 2 ^ P := Nat.pow_le_pow_right (by decide) (by omega)
  have hSeedPart : p ^ (2 ^ a + 1).factorization p ≤ p ^ a.factorization p * 2 ^ (p - 1) :=
    OMA.Erdos1052SeedSharedPower.seed_prime_power_le hp hp2 hpSeed
  exact (Nat.pow_le_pow_right hp.pos (min_le_left _ _)).trans
    (hSeedPart.trans (Nat.mul_le_mul hPower hBase))

end OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1
