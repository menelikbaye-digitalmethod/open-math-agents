import OMAStatements.S_oeis_a094076

-- Same counterexample and covering set as the first proof: 271129 + 2 ^ k is always divisible by one of
-- 3, 5, 7, 13, 17, 241, according to k mod 24. The 24 cases are one decidable statement.
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a094076.main) := fun h => by
  obtain ⟨k, hp⟩ := h 271129 (by norm_num)
  obtain ⟨P, -, h1, h2, a, b⟩ := (by decide : ∀ r < 24, ∃ P ∈ [3, 5, 7, 13, 17, 241],
    1 < P ∧ P < 242 ∧ 2 ^ 24 ≡ 1 [MOD P] ∧ 271129 + 2 ^ r ≡ 0 [MOD P]) (k % 24) (Nat.mod_lt _ (by norm_num))
  have := Nat.two_pow_pos k
  have e := ((a.pow (k / 24)).mul_right (2 ^ (k % 24))).add_left 271129
  rw [one_pow, one_mul, ← pow_mul, ← pow_add, Nat.div_add_mod] at e
  rcases hp.eq_one_or_self_of_dvd P (Nat.modEq_zero_iff_dvd.1 (e.trans b)) with h | h <;> omega
