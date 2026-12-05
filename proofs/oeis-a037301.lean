import OMAStatements.S_oeis_a037301
-- 4k+1 and 4k+2 have equal binary digit sums but ternary digit sums of opposite parity.
open OMA.S_oeis_a037301 in
theorem OMA.solution : type_of% @OMA.S_oeis_a037301.main := by
  refine ⟨fun n run => ?_, by unfold equalDigitSums; decide⟩
  have e (k : ℕ) : (Nat.digits 2 (2 * k)).sum = (Nat.digits 2 k).sum := by
    rcases eq_or_ne k 0 with rfl | hk
    · rfl
    · simpa only [zero_add, List.sum_cons] using congrArg List.sum (Nat.digits_add 2 (by decide) 0 k (by decide) (.inr hk))
  have o (k : ℕ) := Nat.digits_add 2 (by decide) 1 k (by decide) (.inl one_ne_zero)
  obtain ⟨k, hk⟩ : ∃ k, n ≤ 4 * k + 1 ∧ 4 * k + 2 < n + 5 := ⟨(n + 2) / 4, by omega⟩
  have h1 := run (4 * k + 1 - n) (by omega)
  have h2 := run (4 * k + 2 - n) (by omega)
  rw [show n + (4 * k + 1 - n) = 1 + 2 * (2 * k) by omega] at h1
  rw [show n + (4 * k + 2 - n) = 2 * (1 + 2 * k) by omega] at h2
  unfold equalDigitSums at h1 h2
  rw [o, List.sum_cons, e] at h1
  rw [e, o, List.sum_cons] at h2
  have p := Nat.modEq_digits_sum 2 3 (by decide) (1 + 2 * (2 * k))
  have q := Nat.modEq_digits_sum 2 3 (by decide) (2 * (1 + 2 * k))
  unfold Nat.ModEq at p q
  omega
