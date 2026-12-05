import OMAStatements.S_oeis_a173643

-- Problem: A173643: Positive numbers of form 2^m - 2^l - 3*2^k (A172233) divisible by 9, divided by 9.
-- Shorter proof of the disproof first found by @agchua, with the same witness:
-- 27 = 2^5 - 2^1 - 3*2^0 is a term of A172233 and 27/9 = 3 = 2^0 * 3, so the conjecture would give
-- (8^m - (-1)^m - 3) * 4^k = 60 with k, m > 0. Write k = k'+1, m = m'+1 and split on (-1)^m = 1 or -1:
-- the left side becomes 32*A - 16*B or 32*A - 8*B (A = 8^m' * 4^k', B = 4^k'), and neither can equal 60.

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a173643.main) := by
  intro H
  obtain ⟨k, m, hk, hm, h⟩ := H 27 0 3 ⟨by norm_num, 5, 1, 0, by norm_num⟩ ⟨3, rfl⟩ rfl ⟨1, rfl⟩
  have h4 : ((8 : ℤ) ^ m - (-1) ^ m - 3) * 4 ^ k = 60 := by
    exact_mod_cast (by linear_combination -18 * h : ((8 : ℚ) ^ m - (-1) ^ m - 3) * 4 ^ k = 60)
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt hm
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hk
  rcases neg_one_pow_eq_or ℤ (0 + m + 1) with s | s <;> rw [s] at h4 <;> ring_nf at h4 <;> omega
