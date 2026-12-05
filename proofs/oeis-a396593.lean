import OMAStatements.S_oeis_a396593

open OMA.S_oeis_a396593

theorem OMA.solution : type_of% @OMA.S_oeis_a396593.main := by
  intro hG
  constructor
  · intro k hk
    have h1 : diff k 0 = 1 := hG k hk
    have h2 : diff (k + 1) 0 = 1 := hG (k + 1) (by omega)
    rw [diff, h1] at h2
    simp only [zero_add] at h2
    omega
  · intro k n h1 h2
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> simp [diff, h1, h2]
