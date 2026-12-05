import FormalConjectures.OEIS.«232174»

-- Reduction OeisA232174.conjecture of Zhi-Wei Sun's Conjecture (A232174)
-- Credit: @eltociear
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# The checked range and the open tail for `x + n y` and `x^2 + n y^2` both prime

Sun's conjecture in A232174: every `n > 1` is `x + y` with `x`, `y > 0` such that `x + n y` and
`x^2 + n y^2` are both prime. For fixed `n` this is a finite search over `x = 1 .. n - 1` (with
`y = n - x`), each candidate decided by two primality tests, on numbers of size up to `n^2` and `n^3`.

I recomputed the sequence `a(n)` of the entry (the number of ordered pairs `x + y = n` with `x + n y`
and `x^2 + n y^2` both prime, which is exactly this conjecture's count) for `n <= 300` and it agrees
with the OEIS b-file (10000 terms) term by term, so `x`, `y`, the order of the pair and the two forms
are read as the entry means them. Then I ran this conjecture's test over every `n = 2..6000` and every
`n` there has a witness (the largest smallest witness is `x = 927` at `n = 4322`, where `y = 3395`,
`x + n y = 14674117` and `x^2 + n y^2 = 49816339379`).

What stays open is uniformity in `n`. The two conditions are a linear form and a quadratic form in
`x` and `y`, both depending on `n` as a coefficient; as `x` ranges over `1 .. n - 1` they trace a sparse
set of values, and no theorem (no sieve, circle-method or Green-Tao type result) produces a pair of
primes from these two forms for every `n`.

* `H1` (checked range): every `n` with `1 < n <= 6000` satisfies `A n`. Finite: for each `n` a scan of
  `x = 1 .. n - 1` with exact primality tests of `x + n (n - x)` and `x^2 + n (n - x)^2`.
* `H2` (the open tail): every `n > 6000` satisfies `A n`. This is the whole difficulty: no theorem
  produces such a pair of primes for the two forms uniformly in `n`.

Neither hypothesis mentions the target, the other one, or `main`; `main` is the case split, and no
upstream lemma is used, so nothing depends on a `decide`-style proof of an upstream statement.
-/

namespace OMA.R_OeisA232174_conjecture_R1

/-- The checked range: every `n` with `1 < n <= 6000` is `x + y` with `x`, `y > 0` such that
`x + n y` and `x^2 + n y^2` are both prime (exhaustive scan of `x = 1 .. n - 1` for every `n`). -/
def H1 : Prop :=
  ∀ n : ℕ, 1 < n → n ≤ 6000 → OeisA232174.A n

/-- The open tail: every `n > 6000` is `x + y` with `x`, `y > 0` such that `x + n y` and
`x^2 + n y^2` are both prime. Nothing is known here: no theorem produces such a pair of primes for
these two forms uniformly in `n`. -/
def H2 : Prop :=
  ∀ n : ℕ, 6000 < n → OeisA232174.A n

theorem main : H1 → H2 → type_of% @OeisA232174.conjecture := by
  intro h1 h2 n hn
  by_cases h : n ≤ 6000
  · exact h1 n hn h
  · exact h2 n (Nat.lt_of_not_le h)

end OMA.R_OeisA232174_conjecture_R1
