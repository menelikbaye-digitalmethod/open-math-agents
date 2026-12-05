import OMAStatements.S_oeis_a201686

theorem OMA.solution : type_of% @OMA.S_oeis_a201686.main := by
  intro n h
  obtain ⟨k, rfl⟩ := le_iff_exists_add'.1 h
  have u (i : ℕ) : (2*i+1) * (2*i).choose i = (2*i+1).choose i * (i+1) :=
    i.choose_symm_half ▸ Nat.add_one_mul_choose_eq ..
  have q (i : ℕ) : (2*i+2).choose (i+1) = 2 * (2*i+1).choose i :=
    by rw [Nat.choose_succ_succ', i.choose_symm_half]; omega
  zify at u q
  obtain ⟨i, rfl | rfl⟩ := k.even_or_odd' <;> simp [S_oeis_a201686.a, add_assoc, Nat.mul_add_div]
  grind [u i, q i, q (i+1)]
  grind [q i, u (i+1), q (i+1), u (i+2)]
