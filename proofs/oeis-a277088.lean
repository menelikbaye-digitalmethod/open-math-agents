import OMAStatements.S_oeis_a277088

open OMA.S_oeis_a277088

private def iterate : ℕ → ℕ → ℕ → ℕ
  | 0, x, _ => x
  | n + 1, x, y => iterate n y ((y ^ 2 + x - 1) / x)

private lemma iterate_eq (n i : ℕ) : iterate n (a i) (a (i + 1)) = a (i + n) := by
  induction n generalizing i with
  | zero => simp [iterate]
  | succ n ih =>
    rw [iterate, ← a.eq_3, ih (i + 1)]
    congr 1
    omega

private def value (n : ℕ) : ℕ := iterate n 5 12

private lemma value_eq (n : ℕ) : value n = a n := by
  unfold value
  have h := iterate_eq n 0
  simpa only [Nat.zero_add, a.eq_1, a.eq_2] using h

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a277088.main) := by
  intro h
  have recurrence := h.1 558 (by decide)
  simp only [← value_eq] at recurrence
  revert recurrence
  decide +kernel
