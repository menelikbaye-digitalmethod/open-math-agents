import OMAStatements.S_oeis_a112701

/-!
With n = k + 2 the partial sums up to k cancel. The remaining terms follow from
(k+3) C(k+2) = 2 (2k+3) C(k+1), by rewriting the central binomial coefficient identity
as a Catalan identity while casting to integers.

This shortens the proof from PR #48489.
-/

theorem OMA.solution : type_of% @OMA.S_oeis_a112701.main := by
  intro n hn
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have h := (k + 1).succ_mul_centralBinom_succ
  zify [← succ_mul_catalan_eq_centralBinom] at h
  simp [OMA.S_oeis_a112701.a, Finset.sum_range_succ, add_assoc] at h ⊢
  exact mul_left_cancel₀ (by positivity : (k : ℤ) + 2 ≠ 0) (by linear_combination 7 ^ (k + 2) * h)
