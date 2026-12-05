import OMAStatements.S_oeis_a218263
lemma B (k : ℕ) :
    (k + 3) * (k + 2).choose ((k + 2) / 2) = 2 * (k + 1).choose ((k + 1) / 2) + 4 * (k + 1) * k.choose (k / 2) := by
  obtain ⟨t, rfl | rfl⟩ := Nat.even_or_odd' k <;>
  have := Nat.add_one_mul_choose_eq (2*t) t <;>
  have := Nat.add_one_mul_choose_eq (2*(t+1)) (t+1) <;>
  simp [Nat.mul_add_div, add_assoc, mul_add, ↓Nat.choose_symm_half, Nat.choose_succ_succ' (2*t+1) t] at * <;>
  linarith

theorem OMA.solution : type_of% @OMA.S_oeis_a218263.main := by
  intro I _ _ hI a ha n hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have i0 := hI (m + 2) (by omega)
  have i1 := hI (m + 3) (by omega)
  have i2 := hI (m + 4) (by omega)
  have b0 := B m
  have b1 := B (m + 1)
  have b2 := B (m + 2)
  qify at b0 b1 b2
  push_cast [ha, add_assoc] at *
  grind
