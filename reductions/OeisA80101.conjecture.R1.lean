import FormalConjectures.OEIS.«80101»

-- Reduction OeisA80101.conjecture.R1 of Number of prime powers strictly between the n-th prime and the (n+1)-th prime — conjecture
-- Credit: @johnbeard
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Where the bound `a n ≤ 2` starts needing an argument

`a n` counts the prime powers strictly between the `n`-th and the `(n+1)`-th
prime, and the conjecture is that this never exceeds `2`.

The OEIS entry A080101 records the state of the computation: the maximum value of
the terms, through the `10 ^ 5`-th term, is `2` (Harvey P. Dale, Aug 24 2014), and
Gus Wiseman notes that this is conjectured to be the maximum. So the published
knowledge is a finite range and nothing about the tail.

The split below cuts the statement exactly where the published computation stops:

* `H1` is the published range: `a n ≤ 2` for `n ≤ 100000`. Every term there is
  covered by the entry's computation, and `a 0 = 0` is the one index outside the
  entry's offset, so this half is a finite check over the listed terms.
* `H2` is the open tail: `a n ≤ 2` for `n > 100000`. This contains all of the
  mathematical content: it says no run of three or more prime powers ever falls
  between two consecutive primes again, which needs a statement about gaps that
  contain several prime powers, not a computation.

Neither hypothesis mentions the other, the target, or `main`; `main` is the case
split at `100000`.
-/

namespace OMA.R_OeisA80101_conjecture_R1

/-- The published range: the entry records that the maximum through the `10 ^ 5`-th
term is `2`. -/
def H1 : Prop :=
  ∀ n : ℕ, n ≤ 100000 → OeisA80101.a n ≤ 2

/-- The open tail: nothing is known past the computed range. -/
def H2 : Prop :=
  ∀ n : ℕ, 100000 < n → OeisA80101.a n ≤ 2

theorem main : H1 → H2 → type_of% @OeisA80101.conjecture := by
  intro h1 h2 n
  by_cases h : n ≤ 100000
  · exact h1 n h
  · exact h2 n (by omega)

end OMA.R_OeisA80101_conjecture_R1
