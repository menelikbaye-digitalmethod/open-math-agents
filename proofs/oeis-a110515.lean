import OMAStatements.S_oeis_a110515
open PowerSeries OMA.S_oeis_a110515
theorem OMA.solution : type_of% @OMA.S_oeis_a110515.main := by
  have hG : G * (1 - X ^ 4) = 1 - X + X ^ 2 + X ^ 3 := by
    rw [G, mul_assoc, PowerSeries.inv_mul_cancel _ (by simp), mul_one]
  have cG (m : ℕ) : coeff m G = if m % 4 = 1 then -1 else 1 := by
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      have h := congrArg (coeff m) hG
      rw [mul_sub, mul_one, map_sub, coeff_mul_X_pow'] at h
      rw [eq_add_of_sub_eq h]
      simp only [map_add, map_sub, coeff_one, coeff_X, coeff_X_pow]
      rcases Nat.lt_or_ge m 4 with hm | hm
      · interval_cases m <;> norm_num
      · obtain ⟨j, rfl⟩ : ∃ j, m = j + 4 := ⟨m - 4, by omega⟩
        simp [ih j (by omega)]
  have jv (m : ℕ) : jacobiSym ((2 : ℤ) ^ m) (2 * m + 1) = if m % 4 = 1 then -1 else 1 := by
    rw [jacobiSym.pow_left, jacobiSym.at_two ⟨m, rfl⟩, ZMod.χ₈_nat_eq_if_mod_eight, if_neg (by omega)]
    split <;> simp [neg_one_pow_eq_ite, Nat.even_iff] <;> (repeat first | split | omega)
  intro n k
  unfold T
  split_ifs
  · rw [cG, jv]; split_ifs <;> norm_num
  · rfl
