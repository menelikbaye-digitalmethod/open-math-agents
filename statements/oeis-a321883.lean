import Mathlib

/-!
# A321883: nonnegative integers n for which n! + 1 is not a square

Source: https://oeis.org/A321883
Credit: @jarrettbranch

A321883 lists the nonnegative integers `n` for which `n! + 1` is not a square:
`0, 1, 2, 3, 6, 8, 9, 10, ...`. It is the complement of A146968 (Brocard's problem). The entry
records: *A weak form of Szpiro's conjecture implies that there are only finitely many nonnegative
integers that are not in the sequence (cf. Overholt, 1993).*

Conventions:
* The nonnegative integers that are not in the sequence are exactly the `n` with `n! + 1` a perfect
  square. `main` states that this set is finite (so far `4, 5, 7` are the only known members).
-/

namespace OMA.S_oeis_a321883

/-- The nonnegative integers not in A321883: those `n` with `n! + 1` a perfect square. -/
def notTerms : Set ℕ := {n | IsSquare (n.factorial + 1)}

/-- OEIS A321883 conjecture (implied by a weak form of Szpiro's conjecture): only finitely many
nonnegative integers are not in the sequence. -/
theorem main : notTerms.Finite := by
  sorry

end OMA.S_oeis_a321883
