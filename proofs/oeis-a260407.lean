import OMAStatements.S_oeis_a260407

theorem OMA.solution : type_of% @OMA.S_oeis_a260407.main := by
  intro n _
  constructor
  · intro h k _
    have h2 : 2 ^ (n - 1) - 1 ∣ (2 ^ (n - 1)) ^ k - 1 ^ k := Nat.sub_dvd_pow_sub_pow (2 ^ (n - 1)) 1 k
    rw [one_pow, ← pow_mul, mul_comm, pow_mul] at h2
    exact h.trans h2
  · intro h
    simpa using h 1 le_rfl
