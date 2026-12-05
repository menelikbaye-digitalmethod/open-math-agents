import OMAStatements.S_oeis_a317745

open OMA.S_oeis_a317745

theorem a1 : A085090 1 = 0 := by
  unfold A085090; simp [Nat.not_prime_one]

theorem prime_of_ne {n : ℕ} (h : A085090 n ≠ 0) : (2 * n - 1).Prime ∧ A085090 n = 2 * n - 1 := by
  unfold A085090 at *
  split_ifs at * with hp
  · exact ⟨hp, rfl⟩
  · exact absurd rfl h

theorem OMA.solution : type_of% @OMA.S_oeis_a317745.main := by
  intro n k _ _ hn hk
  unfold T at hn hk
  rw [a1, add_zero] at hn
  rw [a1, zero_add] at hk
  obtain ⟨hp, he⟩ := prime_of_ne hn
  obtain ⟨hq, hf⟩ := prime_of_ne hk
  exact ⟨2 * n - 1, 2 * k - 1, hp, hq, by unfold T; rw [he, hf]⟩
