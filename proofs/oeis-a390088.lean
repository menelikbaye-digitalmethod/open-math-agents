import OMAStatements.S_oeis_a390088

-- Problem: A390088: a(n) is the least integer base b > 1 in which the representation of n uses only prime digits; or 0 if no such base exists.
-- Upstream: formal-conjectures statements/oeis-a390088.lean:0 (declaration OMA.S_oeis_a390088.main)
-- Credit: @agchua (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.
-- Proof idea: a(k) = 0 iff no base 2 <= b <= k + 1 works. Bases that work: k + 1 for
-- k = 2, 3, 5, 7 (one prime digit); b = (k - 2)/2 for even k >= 8 (digits 2, 2) and
-- b = (k - 3)/2 for odd k >= 11 (digits 3, 2). For k = 0 the range is empty, and for
-- k = 1, 4, 6, 9 every base 2 <= b <= k + 1 is checked by computing the digits.

open OMA.S_oeis_a390088 in
theorem OMA.solution : type_of% @OMA.S_oeis_a390088.main := by
  intro k
  unfold a PrimeDigits
  split_ifs with h
  · refine iff_of_false (by simp) ?_
    obtain ⟨b, hb2, hb, hok⟩ := h
    rintro (rfl | rfl | rfl | rfl | rfl) <;> interval_cases b <;> norm_num at hok
  · refine iff_of_true rfl (not_not.1 fun hk => h ?_)
    by_cases h8 : k < 8
    · exact ⟨k + 1, by interval_cases k <;> simp at hk <;> norm_num⟩
    obtain ⟨b, x, rfl, hx, hb⟩ : ∃ b x, k = x + b * 2 ∧ (x = 2 ∨ x = 3) ∧ x < b :=
      ⟨k / 2 - 1, 2 + k % 2, by omega, by omega, by omega⟩
    refine ⟨b, by omega, by omega, ?_⟩
    rw [Nat.digits_add b (by omega) x 2 hb (by omega), Nat.digits_of_lt b 2 two_ne_zero (by omega)]
    rcases hx with rfl | rfl <;> norm_num
