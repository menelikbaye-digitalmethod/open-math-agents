import OMAStatements.S_oeis_a294643

open OMA.S_oeis_a294643

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a294643.main) := by
  intro h
  obtain ⟨k, hk⟩ := h 0 le_rfl
  have hz : ∀ n : ℕ, f^[n] 0 = 0 := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply', ih]; decide
  rw [hz k] at hk
  exact absurd hk (by decide)
