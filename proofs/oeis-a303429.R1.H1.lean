import OMAReductions.R_oeis_a303429_R1

-- Step oeis-a303429.R1.H1: hypothesis H1 of reduction oeis-a303429.H1
-- Credit: @pich
-- H1 := ∀ n : ℕ, n ≤ 200 →     (1 < n → ∃ k m x y : ℕ, 3 ^ k + 5 ^ m + x ^ 2 + y ^ 2 = n)

theorem OMA.solution : OMA.R_oeis_a303429_R1.H1 := by
  intro n hn h1n
  have h : ∃ k : Fin 5, ∃ m : Fin 4, ∃ x : Fin 15, ∃ y : Fin 15,
      3 ^ k.val + 5 ^ m.val + x.val ^ 2 + y.val ^ 2 = n := by
    interval_cases n <;> decide
  obtain ⟨k, m, x, y, h⟩ := h
  exact ⟨k.val, m.val, x.val, y.val, h⟩
