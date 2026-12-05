import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R2_H2_R1_H1_R1_H1_R1_H4_R1

/-!
For each of the three primes, some odd power of 2 is congruent to one.
For any smaller odd prime base, the hypotheses force the exponent to be one.
-/

private lemma binary_factor_excluded (s a : ℕ) (hs : s ∈ ({31, 223, 607} : Finset ℕ)) :
    ¬ s ∣ 1 + 2 ^ a := by
  obtain ⟨d, hodd, hperiod, hdistinct⟩ :
      ∃ d : ℕ, Odd d ∧ (2 : ZMod s) ^ d = 1 ∧ (-1 : ZMod s) ≠ 1 := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl | rfl | rfl
    · exact ⟨5, by decide, by decide, by decide⟩
    · exact ⟨37, by decide, by decide, by decide⟩
    · exact ⟨303, by decide, by decide +kernel, by decide⟩
  intro h
  have hz := (ZMod.natCast_eq_zero_iff (1 + 2 ^ a) s).2 h
  push_cast at hz
  have hneg : (2 : ZMod s) ^ a = -1 := by linear_combination hz
  have hpow : ((2 : ZMod s) ^ a) ^ d = 1 := by
    rw [← pow_mul, Nat.mul_comm a d, pow_mul, hperiod, one_pow]
  rw [hneg, hodd.neg_one_pow] at hpow
  exact hdistinct hpow

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R2_H2_R1_H1_R1_H1_R1_H4_R1.H1 := by
  intro n hn S hS hlarge hsmall s hs hsn
  have primes : ∀ q ∈ ({31, 223, 607} : Finset ℕ), Nat.Prime q := by decide +kernel
  have hprod : s ∣ ∏ q ∈ n.primeFactors, (1 + q ^ n.factorization q) := by
    rw [OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn]
    exact dvd_mul_of_dvd_right hsn 2
  obtain ⟨b, hb, hfactor⟩ := ((primes s hs).prime.dvd_finsetProd_iff _).mp hprod
  refine ⟨b, hb, ?_, hfactor⟩
  by_contra! hlt
  by_cases htwo : b = 2
  · subst b
    exact binary_factor_excluded s (n.factorization 2) hs hfactor
  obtain ⟨hbprime, hbn, hn0⟩ := Nat.mem_primeFactors.mp hb
  have hone : n.factorization b = 1 := by
    have hpos := hbprime.factorization_pos_of_dvd hn0 hbn
    have hlt2 : ¬ 2 ≤ n.factorization b := by
      intro h
      exact hlt.not_ge (hlarge b ((hS b).2
        ⟨hbprime, htwo, (hbprime.pow_dvd_iff_le_factorization hn0).2 h⟩))
    omega
  have exclude : ∀ q ∈ ({31, 223, 607} : Finset ℕ),
      ∀ r ∈ ({2, 3, 5, 7, 19, 31, 223, 607} : Finset ℕ), ¬ q ∣ 1 + r := by decide
  rw [hone, pow_one] at hfactor
  exact exclude s hs b (hsmall b hbprime hbn hlt) hfactor
