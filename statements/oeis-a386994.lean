import Mathlib

/-!
# A386994: Number of 2-dense sublists of divisors of the n-th Fibonacci number.

Source: https://oeis.org/A386994
Credit: @kristianstoyl

The conjecture stated here, from the FORMULA section of the entry:

  a(n) = A237271(A000045(n)), n >= 1. (conjectured).

Definitions and reading choices.
* A386994 (offset 0). From the entry: "In a sublist of divisors of k the terms are in increasing
  order and two adjacent terms are the same two adjacent terms in the list of divisors of k. The
  2-dense sublists of divisors of k are the maximal sublists whose terms increase by a factor of at
  most 2." So the sorted list of divisors is cut between adjacent divisors d < e with e > 2*d, and
  the pieces are counted; this is the Mathematica program of the entry,
  Length[Split[Divisors[Fibonacci[n]], #2 <= 2*# &]]. Here `blockCount k` is this count for k
  (`List.splitBy` on the sorted divisor list) and a(n) = `blockCount (Nat.fib n)`.
  Checked with `#eval` against the DATA for n = 1..30 (1, 1, 1, 2, 2, 1, 2, 4, 2, 4, 2, 1, 2, 4,
  4, 8, 2, 3, 4, 8, 4, 4, 2, 1, 6, 4, 4, 12, 2, 1). At n = 0 (Fibonacci(0) = 0, outside the range
  of the conjecture) the DATA has a(0) = 1 while Mathlib's empty divisor set of 0 gives 0; `main`
  is stated for n >= 1 only, as the conjecture.
* A237271(k) is the number of parts in the symmetric representation of sigma(k). As in the merged
  statement of A386993 in this repository, it is not formalised through the diagram but through
  Hartmut F. W. Hoft's proved characterization (entry A379288, whose row k lists the odd divisors
  d of k with no divisor j of k in the range d/2 < j < d, and has length A237271(k)):
  `sigmaParts k` counts the odd divisors d of k such that every divisor j < d satisfies 2*j <= d.
  Checked with `#eval` against the DATA of A237271 for k = 1..34 (1, 1, 2, 1, 2, 1, 2, 1, 3, 2,
  2, 1, 2, 2, 3, 1, ...).
* `main`: a(n) = A237271(Fibonacci(n)) for every n >= 1, with Fibonacci = `Nat.fib`
  (A000045, F(1) = F(2) = 1).
-/

namespace OMA.S_oeis_a386994

/-- The number of 2-dense sublists of divisors of `k`: maximal runs of adjacent divisors in which
each term is at most twice the previous one. -/
def blockCount (k : ℕ) : ℕ :=
  (k.divisors.sort.splitBy (fun d e => decide (e ≤ 2 * d))).length

/-- A386994(n): the number of 2-dense sublists of divisors of the n-th Fibonacci number. -/
def a (n : ℕ) : ℕ := blockCount (Nat.fib n)

/-- A237271(k), the number of parts in the symmetric representation of sigma(k), by Hoft's
characterization (the length of row k of A379288): the number of odd divisors `d` of `k` such
that every smaller divisor `j` satisfies `2 * j ≤ d`. -/
def sigmaParts (k : ℕ) : ℕ :=
  k.divisors.sort.countP fun d =>
    decide (Odd d ∧ ∀ j ∈ k.divisors, j < d → 2 * j ≤ d)

/-- Conjecture: `a(n) = A237271(A000045(n))` for `n ≥ 1`. -/
theorem main : ∀ n : ℕ, 1 ≤ n → a n = sigmaParts (Nat.fib n) := by
  sorry

end OMA.S_oeis_a386994
