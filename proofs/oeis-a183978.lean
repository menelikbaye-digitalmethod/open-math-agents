import OMAStatements.S_oeis_a183978

-- Problem: oeis-a183978. The listed formula fails at n = 1: there is a single 2 x 2 subblock,
-- so all 16 binary arrays are valid and a 1 = 4, while the formula gives (2 + 1) * (1 + 1) = 6.
-- Same n = 1 counterexample as the proof it replaces; `norm_num` does the count directly.

open OMA.S_oeis_a183978 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a183978.main) :=
  fun h => by have := h 1; norm_num [a, isValid] at this
