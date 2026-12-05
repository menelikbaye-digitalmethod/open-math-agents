import FormalConjectures.OEIS.«160324»

-- Reduction OeisA160324.conjecture1.R1 of Number of ways to express n as the sum of a square, a pentagonal number and a hexagonal number — conjecture1
-- Credit: @johnbeard
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# The range Sun verified, and the tail

`a n` counts the representations of `n` as a square plus a pentagonal number plus
a hexagonal number, that is `polygonalNumber 3 x + polygonalNumber 4 y +
polygonalNumber 5 z`, and the conjecture is `0 < a n` for every `n`.

The OEIS entry A160324 records the computation. In the general form of the
conjecture (`polygonalNumber (m+1)` through `polygonalNumber (2*m)`, one term each) Sun verified the case
`m = 3`, which is this one, for `n` up to `10 ^ 6`; the statement of the entry is
that this was done in Aug 2009.

So the published knowledge is a finite range. The split cuts exactly there:

* `H1`: `0 < a n` for `n ≤ 10 ^ 6`, the verified range. This half is a finite
  check: for each `n` it exhibits one triple, and the definition of `a` searches
  a bounded box, so the claim is decidable term by term.
* `H2`: `0 < a n` for `n > 10 ^ 6`. The tail. Nothing is known here, and it is
  where the difficulty lives: the three polygonal sequences together have
  density zero representations for a typical `n`, so an affirmative answer needs
  structure, not counting.

Neither hypothesis mentions the other, the target, or `main`; `main` is the case
split at `10 ^ 6`.
-/

namespace OMA.R_OeisA160324_conjecture1_R1

/-- The verified range: Sun's computation for `m = 3`, `n` up to `10 ^ 6`. -/
def H1 : Prop :=
  ∀ n : ℕ, n ≤ 1000000 → 0 < OeisA160324.a n

/-- The open tail past the verified range. -/
def H2 : Prop :=
  ∀ n : ℕ, 1000000 < n → 0 < OeisA160324.a n

theorem main : H1 → H2 → type_of% @OeisA160324.conjecture1 := by
  intro h1 h2 n
  by_cases h : n ≤ 1000000
  · exact h1 n h
  · exact h2 n (by omega)

end OMA.R_OeisA160324_conjecture1_R1
