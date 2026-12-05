import OMAStatements.S_oeis_a214615

open OMA.S_oeis_a214615 in
theorem OMA.solution : type_of% @OMA.S_oeis_a214615.main := by
  intro n hn
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  simp [a, meixner]
  ring
