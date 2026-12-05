import OMAStatements.S_oeis_a087262

-- n = 1: the trajectory is 1, 4, 2, 1, ... so its peak is 4, a multiple of 1 that is not 1.
open OMA.S_oeis_a087262 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a087262.main) := fun h => by
  have c (k : ℕ) : collatz^[k] 1 = 1 ∨ collatz^[k] 1 = 4 ∨ collatz^[k] 1 = 2 := by
    induction k with
    | zero => exact .inl rfl
    | succ k ih => rw [Function.iterate_succ_apply']; rcases ih with h | h | h <;> rw [h] <;> decide
  have hb : BddAbove (trajectory 1) := ⟨4, by rintro _ ⟨k, rfl⟩; have := c k; show collatz^[k] 1 ≤ 4; omega⟩
  have := h 1 le_rfl hb (one_dvd _)
  have := le_csSup hb (show 4 ∈ trajectory 1 from ⟨1, by decide⟩)
  omega
