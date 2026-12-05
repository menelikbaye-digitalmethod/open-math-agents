import OMAStatements.S_oeis_a237274

open OMA.S_oeis_a237274 in
theorem OMA.solution : type_of% @OMA.S_oeis_a237274.main := by
  intro n
  obtain ⟨q, r, hr, rfl⟩ : ∃ q r, r < 18 ∧ n = 18 * q + r :=
    ⟨n / 18, n % 18, Nat.mod_lt _ (by norm_num), (Nat.div_add_mod n 18).symm⟩
  rw [show (18 * q + r) % 18 = r by omega]
  simp only [a, A236283, pow_add, pow_mul]
  interval_cases r <;> (norm_num; ring_nf; generalize (q : ℤ) ^ 2 = Q; omega)
