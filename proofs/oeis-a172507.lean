import OMAStatements.S_oeis_a172507

-- Original denominator argument: @Genbox; direct-denominator organization also appears in
-- @caa1982's PR #36296. This proof simplifies the uniform denominator identity in one step.
-- Adding an integer leaves a reduced rational denominator unchanged.
-- The power of ten is nonzero, so the general mkRat denominator formula simplifies directly.
open OMA.S_oeis_a172507 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a172507.main) := by
  rintro ⟨n, _, h⟩
  apply h
  simp [repeatedDecimal, clearingFactor, Rat.natCast_add_den, Rat.den_mkRat, scale, Nat.gcd_comm]

