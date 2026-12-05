import OMAStatements.S_oeis_a007857

open OMA.S_oeis_a007857 in
theorem OMA.solution : type_of% @OMA.S_oeis_a007857.main := by
  intro n hn
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  let T (m : ℕ) : ℚ := (3 * m).choose m
  let C (m : ℕ) : ℚ := (2 * m).choose m
  have tstep (m : ℕ) :
      T (m + 1) = 3 * (3 * m + 1) * (3 * m + 2) * T m / (2 * (m + 1) * (2 * m + 1)) := by
    unfold T
    rw [show 3 * (m + 1) = 3 * m + 3 by omega,
      Nat.cast_choose ℚ (show m + 1 ≤ 3 * m + 3 by omega),
      Nat.cast_choose ℚ (show m ≤ 3 * m by omega),
      show 3 * m + 3 - (m + 1) = 2 * m + 2 by omega, show 3 * m - m = 2 * m by omega]
    simp [Nat.factorial_succ]
    field_simp
    ring
  have cstep (m : ℕ) : C (m + 1) = 2 * (2 * m + 1) * C m / (m + 1) := by
    apply (eq_div_iff (by positivity)).2
    dsimp [C]
    exact_mod_cast (by simpa [Nat.centralBinom, mul_comm] using m.succ_mul_centralBinom_succ)
  have closed (m : ℕ) : a (m + 1) = (2 * T m - C m) / (m + 1) := by simp [a, T, C]
  -- Rewrite each shifted binomial coefficient in terms of the two unshifted ones.
  simp [closed]
  simp only [tstep, cstep]
  push_cast
  field_simp
  ring
