import OMAStatements.S_oeis_a288222
-- Credit: @uchiha-asha

/-!
The statement asks for a real number `m` with `0 < m - a n / n` and `m - a n / n < 0` for every
`n ≥ 1`. No real number is both positive and negative, so already `n = 1` is impossible.
-/

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a288222.main) := fun ⟨_, _, _, h⟩ => by have ⟨a, b⟩ := h 1 le_rfl; linarith
