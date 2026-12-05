import OMAStatements.S_oeis_a353890

-- Credit: @MMexicann

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a353890.main) := by
  rintro ⟨_, h⟩
  have hEq := (h.2.1 29 (by decide) (by decide)).2
  rw [show (2 : ℕ) ^ 29 + 1 = 177 * 3033169 by decide, Nat.totient_mul] at hEq
  · apply hEq.not_lt
    calc
      _ ≤ Nat.totient 177 * 3033169 / 2 + 1 := by
        gcongr
        exact Nat.totient_le _
      _ < _ := by decide
  · decide
