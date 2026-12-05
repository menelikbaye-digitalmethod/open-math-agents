import OMAStatements.S_oeis_a069884

-- Problem: A069884: smallest nontrivial palindromic n-th perfect power with distinct roots.
-- Credit: @jeanibarz
-- Disproof of the statement as formalized: any sequence satisfying Spec has a n = k ^ n with 1 < a n,
-- so 2 ^ n ≤ a n, and no constant bounds it. This exposes a reading issue (the OEIS remark
-- that the sequence is bounded cannot mean a uniform bound on the terms), not a refutation of
-- the intended claim that the sequence has finitely many terms.

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a069884.main) := by
  rintro ⟨a, hS, C, hC⟩
  have hn : 2 ≤ C + 2 := by omega
  obtain ⟨⟨h1, _, k, hk⟩, _⟩ := (hS (C + 2) hn).1
  have hk2 : 2 ≤ k := by
    by_contra hlt
    have hk1 : k ≤ 1 := by omega
    have : k ^ (C + 2) ≤ 1 ^ (C + 2) := Nat.pow_le_pow_left hk1 _
    rw [one_pow] at this
    omega
  have h2 : 2 ^ (C + 2) ≤ k ^ (C + 2) := Nat.pow_le_pow_left hk2 _
  have h3 : C + 2 < 2 ^ (C + 2) := Nat.lt_two_pow_self
  have h4 := hC (C + 2) hn
  omega
