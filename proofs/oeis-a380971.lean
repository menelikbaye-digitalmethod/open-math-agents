import OMAStatements.S_oeis_a380971

/-!
# The first A380971 conjecture as stated is false

Original proof: Robert Joseph (git author); this shorter version lets the kernel evaluate both
sides at the counterexample.

Take `m = 1`, `k = 0`. The left side is `b 2 = B 2 1`, and the even step of the recurrence gives
`B 2 1 = (wt 1 - 1 + 1) * (B 1 1 + B 1 0) = 1 * (1 + 1) = 2`. On the right side `wt 0 = 0`, so the
first term is `b (2 * (2 ^ 0 - 1)) = b 0 = B 0 0 = 1` and the sum runs over the empty range
`Icc 1 0`. The conjecture would force `2 = 1`.
-/

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a380971.main) :=
  fun h => absurd (h.1 1 0) (by decide +kernel)
