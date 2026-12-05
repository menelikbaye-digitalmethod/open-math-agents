import OMAStatements.S_oeis_a083807

theorem OMA.solution : type_of% @OMA.S_oeis_a083807.main := by
  apply Set.infinite_of_forall_exists_gt
  intro k
  have h : k < 10 ^ k := Nat.lt_pow_self (by decide)
  refine ⟨_, ⟨⟨⟨2 + 20 * 10 ^ k, 2, by omega, by decide, rfl⟩, ?_⟩, ?_⟩, ?_⟩
  · intro d hd
    have e : (2 + 20 * 10 ^ k) ^ 2 =
        4 + 10 * (10 ^ k * (8 + 10 * (10 ^ k * 4))) := by ring
    simp (disch := first | decide | positivity | left; decide) only [e, Nat.digits_add,
      Nat.digits_base_pow_mul, Nat.digits_of_lt] at hd
    simp at hd ⊢
    tauto
  · grind
  · nlinarith



