import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R3_H2_R3

-- Step Erdos1052.erdos_1052.R1.H2.R1.H2.R3.H2.R3.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R1.H2.R1.H2.R3.H2.R3
-- Credit: @HomelessNoodles
-- H1 := ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 4 ≤ padicValNat 2 n → n.factorization 3 = 1 →     ((1 : ℚ) + ((2 : ℚ) ^ padicValNat 2 n)⁻¹) * (4 / 3 : ℚ) *       (∏ p ∈ (n.primeFactors.erase 2).erase 3, (1 + ((p : ℚ) ^ n.factorization p)⁻¹)) = 2 ∧     (24 / 17 : ℚ) ≤ ∏ p ∈ (n.primeFactors.erase 2).erase 3, (1 + ((p : ℚ) ^ n.factorization p)⁻¹)

/-
Dividing the balance equation (product of 1 + p ^ e over the prime powers exactly dividing n equals
2 n) by the product of the p ^ e (which is n) gives that the product of 1 + p ^ (-e) is 2. Split off
the factors at 2 (exponent a = v2 n) and at 3 (exponent 1, factor 4/3). Since a is at least 4, the
factor at 2 is at most 17/16, so the rest is at least 2 / ((17/16) (4/3)) = 24/17.
-/

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R3_H2_R3.H1 := by
  intro n hn ha h3
  have hpos : 0 < n := hn.2
  have hn0 : n ≠ 0 := hpos.ne'
  set f : ℕ → ℚ := fun p => 1 + ((p : ℚ) ^ n.factorization p)⁻¹ with hf
  -- the full product of 1 + p^(-e) is 2
  have hfull : ∏ p ∈ n.primeFactors, f p = 2 := by
    have h1 := congrArg (Nat.cast (R := ℚ)) (OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn)
    have h2 := congrArg (Nat.cast (R := ℚ)) (OMA.R_Erdos1052_erdos_1052_R1.prod_primeFactors_pow_self hn0)
    push_cast at h1 h2
    have hterm : ∀ p ∈ n.primeFactors,
        f p = (1 + (p : ℚ) ^ n.factorization p) / ((p : ℚ) ^ n.factorization p) := by
      intro p hp
      have hp0 : ((p : ℚ) ^ n.factorization p) ≠ 0 :=
        pow_ne_zero _ (Nat.cast_ne_zero.mpr (Nat.prime_of_mem_primeFactors hp).ne_zero)
      simp only [hf]
      field_simp
      ring
    rw [Finset.prod_congr rfl hterm, Finset.prod_div_distrib, h1, h2]
    have hnq : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hn0
    field_simp
  have h2mem : 2 ∈ n.primeFactors := by
    refine Nat.mem_primeFactors.mpr ⟨Nat.prime_two, ?_, hn0⟩
    exact (dvd_pow_self 2 (by omega : padicValNat 2 n ≠ 0)).trans pow_padicValNat_dvd
  have h3mem : 3 ∈ n.primeFactors.erase 2 := by
    refine Finset.mem_erase.mpr ⟨by norm_num, ?_⟩
    rw [← Nat.support_factorization, Finsupp.mem_support_iff]
    omega
  have hf2 : f 2 = 1 + ((2 : ℚ) ^ padicValNat 2 n)⁻¹ := by
    simp only [hf, Nat.factorization_def n Nat.prime_two]
    norm_num
  have hf3 : f 3 = 4 / 3 := by
    simp only [hf, h3]
    norm_num
  have hsplit : ∏ p ∈ n.primeFactors, f p =
      f 2 * (f 3 * ∏ p ∈ (n.primeFactors.erase 2).erase 3, f p) := by
    rw [Finset.mul_prod_erase _ _ h3mem, Finset.mul_prod_erase _ _ h2mem]
  have hid : ((1 : ℚ) + ((2 : ℚ) ^ padicValNat 2 n)⁻¹) * (4 / 3 : ℚ) *
      (∏ p ∈ (n.primeFactors.erase 2).erase 3, f p) = 2 := by
    have h := hfull
    rw [hsplit, hf2, hf3] at h
    rw [mul_assoc]
    exact h
  refine ⟨hid, ?_⟩
  set P := ∏ p ∈ (n.primeFactors.erase 2).erase 3, f p with hP
  have hP0 : 0 ≤ P := Finset.prod_nonneg (fun p _ => by positivity)
  have hx0 : (0 : ℚ) ≤ ((2 : ℚ) ^ padicValNat 2 n)⁻¹ := by positivity
  have hx : ((2 : ℚ) ^ padicValNat 2 n)⁻¹ ≤ 1 / 16 := by
    have h16 : (2 : ℚ) ^ 4 ≤ (2 : ℚ) ^ padicValNat 2 n :=
      pow_le_pow_right₀ (by norm_num) ha
    rw [inv_le_comm₀ (by positivity) (by norm_num)]
    norm_num at h16 ⊢
    linarith
  nlinarith [hid, hx, hx0, hP0, mul_le_mul_of_nonneg_right hx hP0]
