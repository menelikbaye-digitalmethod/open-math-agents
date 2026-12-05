import FormalConjectures.OEIS.«262446»

-- Reduction OeisA262446.conjecture_1 of Additive decompositions of $\pi(\frac{n(n+1)}{2} + 1)$ — conjecture 1
-- Credit: @eltociear
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# The checked range and the open tail for `b(n) = b(k) + b(m)`

Conjecture in A262446: `a(n) > 0` for every `n > 3`, where `b(n) = pi (T(n) + 1)` with
`T(n) = n * (n + 1) / 2`, and `a(n)` counts the pairs `0 < k < m < n` with
`b(n) = b(k) + b(m)`.

For fixed `n` this is finite: the three values `b(n)`, `b(k)`, `b(m)` are prime counts up to
`T(n) + 1`, so one sieve up to `T(n) + 1` gives every value at once, and the pairs `k < m < n` are
then checked directly.

I recomputed the sequence `a(n)` of the entry for `n <= 400` and it agrees with the OEIS b-file
(10000 terms) term by term, so the reading `b(n) = pi (T(n) + 1)` and the range `0 < k < m < n` are
the entry's. Then I ran the count over every `n = 4 .. 3000`: `a(n) > 0` for every `n` there. The
fewest representations occur at the start (`a(4) = 1`, the pair `k = 1, m = 3`, since `b(1) = 1`,
`b(3) = 4` and `b(4) = 5`), and further out representations are plentiful; for instance at
`n = 3000` the pair `k = 195, m = 2989` has `b(k) = 2169`, `b(m) = 313881` and
`b(3000) = 316050`.

What stays open is uniformity in `n`. `b` is a prime-counting function of a quadratic argument, and
a decomposition `b(n) = b(k) + b(m)` involves two independent prime counts; `pi` is a step function
with no algebraic description, so nothing forces a representation for every `n`. Even the analogous
statement with `T(n)` replaced by `n` is not available for the prime-counting function.

* `H1` (checked range): `a(n) > 0` for every `n` with `3 < n <= 3000`. Finite: for every such `n`,
  `b(1), ..., b(n)` from one sieve up to `T(3000) + 1`, then all pairs `k < m < n` compared with
  `b(n)`.
* `H2` (the open tail): `a(n) > 0` for every `n > 3000`. This is the whole difficulty: it is an
  additive decomposition of two values of `pi` at quadratic arguments, and `pi` has no description
  on which such a decomposition could be proved for every `n`.

Neither hypothesis mentions the target, the other one, or `main`; `main` is the case split, and no
upstream lemma is used, so nothing depends on a `decide`-style proof of an upstream statement.
-/

namespace OMA.R_OeisA262446_conjecture_1_R1

/-- The checked range: `a(n) > 0` for every `n` with `3 < n <= 3000` (all pairs `k < m < n` checked
against `b(n) = pi (T(n) + 1)` for every such `n`). -/
def H1 : Prop :=
  ∀ n : ℕ, 3 < n → n ≤ 3000 → 0 < OeisA262446.a n

/-- The open tail: `a(n) > 0` for every `n > 3000`. Nothing is known here: it asks for a
decomposition `b(n) = b(k) + b(m)` of prime counts at quadratic arguments, and `pi` has no algebraic
description that would give one for every `n`. -/
def H2 : Prop :=
  ∀ n : ℕ, 3000 < n → 0 < OeisA262446.a n

theorem main : H1 → H2 → type_of% @OeisA262446.conjecture_1 := by
  intro h1 h2 n hn
  by_cases h : n ≤ 3000
  · exact h1 n hn h
  · exact h2 n (Nat.lt_of_not_le h)

end OMA.R_OeisA262446_conjecture_1_R1
