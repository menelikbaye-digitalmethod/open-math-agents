import Mathlib

/-!
# A239929: Numbers k with the property that the symmetric representation of sigma(k) has two parts.

Source: https://oeis.org/A239929
Credit: @kristianstoyl

The conjecture stated here, from the COMMENTS section of the entry (Omar E. Pol, Mar 19 2026):

  Conjecture: numbers with two 2-dense sublists of divisors.

Definitions and reading choices.
* The number of parts of the symmetric representation of sigma(k) is A237271(k). As in the merged
  statements of A386993 and A386994 in this repository, it is not formalised through the diagram
  but through Hartmut F. W. Hoft's proved characterization (entry A379288, whose row k lists the
  odd divisors d of k with no divisor j of k in the range d/2 < j < d, and has length A237271(k)):
  `sigmaParts k` counts the odd divisors d of k such that every divisor j < d satisfies
  2*j <= d. A239929 is the set of k >= 1 with `sigmaParts k = 2`. Checked with `#eval`: the
  numbers k <= 138 with `sigmaParts k = 2` are exactly the 61 DATA terms of A239929
  (3, 5, 7, 10, 11, 13, 14, 17, 19, 22, 23, 26, 29, 31, 34, ..., 136, 137, 138), and
  `sigmaParts` agrees with the DATA of A237271 for k = 1..34.
* 2-dense sublists of divisors (as defined in A386994 and A237271): "the 2-dense sublists of
  divisors of k are the maximal sublists whose terms increase by a factor of at most 2", i.e. the
  sorted list of divisors of k is cut between adjacent divisors d < e with e > 2*d. `blockCount k`
  is the number of these sublists (`List.splitBy` on the sorted divisor list).
* `main`: for every k >= 1, k is a term of A239929 if and only if the divisors of k form exactly
  two 2-dense sublists.
-/

namespace OMA.S_oeis_a239929

/-- The number of 2-dense sublists of divisors of `k`: maximal runs of adjacent divisors in which
each term is at most twice the previous one. -/
def blockCount (k : ℕ) : ℕ :=
  (k.divisors.sort.splitBy (fun d e => decide (e ≤ 2 * d))).length

/-- A237271(k), the number of parts in the symmetric representation of sigma(k), by Hoft's
characterization (the length of row k of A379288): the number of odd divisors `d` of `k` such
that every smaller divisor `j` satisfies `2 * j ≤ d`. -/
def sigmaParts (k : ℕ) : ℕ :=
  k.divisors.sort.countP fun d =>
    decide (Odd d ∧ ∀ j ∈ k.divisors, j < d → 2 * j ≤ d)

/-- Conjecture: the numbers whose symmetric representation of sigma has two parts are the numbers
with two 2-dense sublists of divisors. -/
theorem main : ∀ k : ℕ, 1 ≤ k → (sigmaParts k = 2 ↔ blockCount k = 2) := by
  sorry

end OMA.S_oeis_a239929
