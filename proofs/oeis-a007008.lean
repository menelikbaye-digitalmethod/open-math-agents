import OMAStatements.S_oeis_a007008

/-! For n = k + 1 the claim unfolds to
`2 ^ (2k+3) / 4 - C(2k+2, k+1) / 2 = 2 ^ (2k+1) - C(2k+1, k)`, and
`C(2k+2, k+1) = C(2k+1, k) + C(2k+1, k+1) = 2 * C(2k+1, k)` by Pascal and symmetry. -/

open OMA.S_oeis_a007008 in
theorem OMA.solution : type_of% @OMA.S_oeis_a007008.main := by
  rintro (_ | k) h
  · cases h
  · have d : (2 * k + 1 + 1) / 2 = k + 1 := by omega
    show 2 ^ (2 * k + 1 + 2) / 4 - (2 * k + 1 + 1).choose ((2 * k + 1 + 1) / 2) / 2 =
      2 ^ (2 * k + 1) - (2 * k + 1).choose k
    rw [d, Nat.choose_succ_succ', Nat.choose_symm_half, ← two_mul, pow_add]
    simp
