import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R2_H2_R3

-- Step Erdos1052.erdos_1052.R1.H2.R2.H2.R3.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R1.H2.R2.H2.R3
-- Credit: @0xQueenQ
-- H1 := ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 5 ∣ n →     ((1 : ℚ) + ((2 : ℚ) ^ padicValNat 2 n)⁻¹) *       ((1 : ℚ) + ((5 : ℚ) ^ n.factorization 5)⁻¹) *       (∏ p ∈ (n.primeFactors.erase 2).erase 5, (1 + ((p : ℚ) ^ n.factorization p)⁻¹)) = 2

open scoped BigOperators

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R2_H2_R3.H1 := by
  intro n hn hfive
  let weight (p : ℕ) : ℚ := 1 + ((p : ℚ) ^ n.factorization p)⁻¹
  have htwo : 2 ∈ n.primeFactors := by
    have hval := OMA.R_Erdos1052_erdos_1052_R1_H2_R2.two_dvd_of_isUnitaryPerfect hn
    let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have hdvd : 2 ∣ n := by
      simpa using (padicValNat_dvd_iff_le hn.2.ne').mpr hval
    exact Nat.mem_primeFactors.mpr ⟨Nat.prime_two, hdvd, hn.2.ne'⟩
  have hfiveMem : 5 ∈ n.primeFactors.erase 2 :=
    Finset.mem_erase.mpr
      ⟨by decide, Nat.mem_primeFactors.mpr ⟨by decide, hfive, hn.2.ne'⟩⟩
  have hnum : (∏ p ∈ n.primeFactors, (1 + (p : ℚ) ^ n.factorization p)) = 2 * n := by
    exact_mod_cast OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn
  have hden : (∏ p ∈ n.primeFactors, (p : ℚ) ^ n.factorization p) = n := by
    exact_mod_cast OMA.R_Erdos1052_erdos_1052_R1.prod_primeFactors_pow_self hn.2.ne'
  have hquot (p : ℕ) (hp : p ∈ n.primeFactors) :
      weight p = (1 + (p : ℚ) ^ n.factorization p) / (p : ℚ) ^ n.factorization p := by
    have hp0 : (p : ℚ) ≠ 0 := by
      exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero
    have hpow : (p : ℚ) ^ n.factorization p ≠ 0 := pow_ne_zero _ hp0
    unfold weight
    field_simp
    exact add_comm _ _
  have hprod : (∏ p ∈ n.primeFactors, weight p) = 2 := by
    have hn0 : (n : ℚ) ≠ 0 := by exact_mod_cast hn.2.ne'
    rw [Finset.prod_congr rfl hquot, Finset.prod_div_distrib, hnum, hden]
    exact (div_eq_iff hn0).mpr rfl
  have hsplit :
      weight 2 * (weight 5 * ∏ p ∈ (n.primeFactors.erase 2).erase 5, weight p) = 2 := by
    rw [Finset.mul_prod_erase _ _ hfiveMem, Finset.mul_prod_erase _ _ htwo]
    exact hprod
  have hfac : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
  simpa only [weight, hfac, Nat.cast_ofNat, mul_assoc] using hsplit
