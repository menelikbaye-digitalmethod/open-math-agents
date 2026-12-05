import OMAStatements.S_mo_251442

open OMA.S_mo_251442

theorem OMA.solution : type_of% @OMA.S_mo_251442.main := by
  intro k m n
  by_cases hm : k ≤ m
  · have hm0 := (Nat.choose_pos hm).ne'
    by_cases hn : k ≤ n
    · simp only [Nat.not_lt.mpr hm, false_or, hn, true_and]
      rw [← Nat.factorization_le_iff_dvd (Nat.choose_pos hn).ne' hm0]
      constructor
      · intro h p hp
        simpa only [carries, ← Nat.factorization_choose hp hn (Nat.lt_succ_self _),
          ← Nat.factorization_choose hp hm (Nat.lt_succ_self _)] using h p
      · intro h p
        by_cases hp : p.Prime
        · simpa only [carries, ← Nat.factorization_choose hp hn (Nat.lt_succ_self _),
            ← Nat.factorization_choose hp hm (Nat.lt_succ_self _)] using h p hp
        · simp [Nat.factorization_eq_zero_of_not_prime _ hp]
    · simp [Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hn), hn, Nat.not_lt.mpr hm, hm0]
  · simp [Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hm), Nat.lt_of_not_ge hm]
