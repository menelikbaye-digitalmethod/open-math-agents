import OMAStatements.S_oeis_a347365

-- Original parity argument: @rexmhall09. Related pending proofs: @xor2k (#16776)
-- and @sntntHb (#32459). This proof treats both exponents with the same normalization.
-- Uniformly expand the two odd exponents using (-1)^6 = 1.
open OMA.S_oeis_a347365 in
theorem OMA.solution : type_of% @OMA.S_oeis_a347365.main := by
  intro n
  norm_num [a, pow_add, pow_mul]
