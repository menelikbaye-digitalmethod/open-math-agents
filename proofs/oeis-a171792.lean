import OMAStatements.S_oeis_a171792

namespace OMA.A171792

open PowerSeries

lemma cpow (n d : ℕ) :
    coeff n (((X : ℚ⟦X⟧) + X ^ 2) ^ d) = if d ≤ n then ((d.choose (n - d) : ℕ) : ℚ) else 0 := by
  rw [show ((X : ℚ⟦X⟧) + X ^ 2) ^ d = X ^ d * (((1 + Polynomial.X) ^ d : Polynomial ℚ) : ℚ⟦X⟧) by
    push_cast; rw [← mul_pow]; ring,
    coeff_X_pow_mul', Polynomial.coeff_coe, Polynomial.coeff_one_add_X_pow]

end OMA.A171792

open PowerSeries OMA.A171792 in
theorem OMA.solution : type_of% @OMA.S_oeis_a171792.main := by
  intro A h0 hA
  have key (n : ℕ) : 2 * coeff n A = coeff n (X : ℚ⟦X⟧) +
      ∑ d ∈ Finset.Icc ((n + 1) / 2) n, (d.choose (n - d) : ℚ) * coeff d A := by
    have h := congrArg (coeff n) hA
    rw [coeff_smul, map_add, coeff_subst' (HasSubst.of_constantCoeff_zero' (by simp)),
      finsum_eq_sum_of_support_subset (s := Finset.Icc ((n + 1) / 2) n)] at h
    · rw [Finset.sum_congr rfl fun d hd => by
        rw [cpow, if_pos (Finset.mem_Icc.1 hd).2, smul_eq_mul, mul_comm]] at h
      simp only [smul_eq_mul] at h
      linarith
    · intro d hd
      rw [Function.mem_support, cpow] at hd
      split_ifs at hd
      · have : ¬ d < n - d := fun h2 => hd (by simp [Nat.choose_eq_zero_of_lt h2])
        simp; omega
      · simp at hd
  refine ⟨by have := key 1; simp at this; linarith, fun n hn => ?_⟩
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have := key (m + 1)
  rw [Finset.sum_Icc_succ_top (by omega), coeff_X, if_neg (by omega)] at this
  simp at this ⊢
  linarith
