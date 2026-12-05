import OMAStatements.S_oeis_a296806

-- Same counterexample and covering set as the first proof: for p = 1777796 every 3555593 + 2 ^ n is
-- divisible by one of 3, 5, 7, 13, 17, 241, according to n mod 24, so the set of primes is empty.
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a296806.main) := fun h => by
  obtain ⟨q, hq, n, hn⟩ := (h 1777796 (by norm_num)).nonempty
  have hpos := Nat.two_pow_pos n
  obtain rfl : q = 3555593 + 2 ^ n := by omega
  obtain ⟨P, -, h1, h2, a, b⟩ := (by decide : ∀ r < 24, ∃ P ∈ [3, 5, 7, 13, 17, 241],
    1 < P ∧ P < 242 ∧ 2 ^ 24 ≡ 1 [MOD P] ∧ 3555593 + 2 ^ r ≡ 0 [MOD P]) (n % 24) (Nat.mod_lt _ (by norm_num))
  have e := ((a.pow (n / 24)).mul_right (2 ^ (n % 24))).add_left 3555593
  rw [one_pow, one_mul, ← pow_mul, ← pow_add, Nat.div_add_mod] at e
  rcases hq.eq_one_or_self_of_dvd P (Nat.modEq_zero_iff_dvd.1 (e.trans b)) with h | h <;> omega
