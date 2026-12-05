import OMAStatements.S_oeis_a330904

open OMA.S_oeis_a330904

lemma A (n : ℕ) : balancedTernaryDigitSum n % 2 = n % 2 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    have := ih (n / 3 + 1); have := ih (n / 3)
    rw [balancedTernaryDigitSum]; split_ifs <;> omega

lemma B (k : ℕ) : (Nat.digits 2 (4 * k + 1)).count 1 = (Nat.digits 2 (4 * k + 1 + 1)).count 1 := by
  rcases k with _ | k
  · simp
  have := Nat.digits_add 2 one_lt_two
  rw [show 4 * (k + 1) + 1 + 1 = 0 + 2 * (1 + 2 * (k + 1)) by omega,
    show 4 * (k + 1) + 1 = 1 + 2 * (0 + 2 * (k + 1)) by omega, this, this, this, this] <;> simp

theorem OMA.solution : type_of% @OMA.S_oeis_a330904.main := by
  intro n h
  obtain ⟨i, hi, k, hk⟩ : ∃ i < 4, ∃ k, n + i = 4 * k + 1 := ⟨4 * ((n + 2) / 4) + 1 - n, by omega, (n + 2) / 4, by omega⟩
  have h1 := h ⟨i, by omega⟩
  have h2 := h ⟨i + 1, by omega⟩
  simp only [MatchingDigitSums, ← add_assoc, hk] at h1 h2
  have := A (4 * k + 1); have := A (4 * k + 1 + 1); have := B k
  omega
