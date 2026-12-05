import OMAStatements.S_oeis_a185078

open OMA.S_oeis_a185078

-- For an all-ones exponent, infinitary coprimality below the power of two
-- coincides with ordinary coprimality, so Mathlib's totient formula applies.
theorem OMA.solution : type_of% @OMA.S_oeis_a185078.main := by
  let witness (j : ℕ) := 2 ^ (2 ^ (j + 1) - 1)
  have exp_ge (j : ℕ) : 2 ≤ 2 ^ (j + 1) := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (by omega : 1 ≤ j + 1)
  refine Set.infinite_of_injective_forall_mem (f := witness) (fun a b hab => ?_) (fun j => ?_)
  · have h := Nat.pow_right_injective (le_rfl (a := 2)) hab
    have h' : 2 ^ (a + 1) = 2 ^ (b + 1) := by
      have := exp_ge a
      have := exp_ge b
      omega
    have := Nat.pow_right_injective (le_rfl (a := 2)) h'
    omega
  · let e := 2 ^ (j + 1) - 1
    have hj := exp_ge j
    have he : 0 < e := by dsimp [e]; omega
    have hn : 2 ≤ 2 ^ e := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) he
    change 2 ≤ 2 ^ e ∧ 2 * iphi (2 ^ e) = 2 ^ e
    refine ⟨hn, ?_⟩
    have hphi : iphi (2 ^ e) = Nat.totient (2 ^ e) := by
      rw [iphi, Nat.totient_eq_card_coprime]
      congr 1
      ext m
      simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_range]
      by_cases hm : m < 2 ^ e
      · by_cases hzero : m = 0
        · subst m
          simp [he.ne']
        have hmpos : 1 ≤ m := by omega
        have hv : m.factorization 2 < e :=
          (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
            ((Nat.le_of_dvd (Nat.pos_of_ne_zero hzero) (Nat.ordProj_dvd m 2)).trans_lt hm)
        have hfac : (2 ^ e).factorization 2 = e := by
          simp [Nat.Prime.factorization_pow Nat.prime_two]
        simp only [hm, and_true, true_and, hmpos, InfCoprime,
          Nat.primeFactors_prime_pow he.ne' Nat.prime_two, Finset.mem_singleton, forall_eq,
          hfac, e, Nat.and_two_pow_sub_one_eq_mod]
        rw [Nat.mod_eq_of_lt (show m.factorization 2 < 2 ^ (j + 1) by dsimp [e] at hv; omega),
          Nat.factorization_eq_zero_iff]
        simp [Nat.prime_two, hzero, ← even_iff_two_dvd, Nat.not_even_iff_odd]
      · simp [hm]
    rw [hphi, Nat.totient_prime_pow Nat.prime_two he]
    simp only [Nat.reduceSub, mul_one]
    rw [← pow_succ', Nat.sub_add_cancel he]
