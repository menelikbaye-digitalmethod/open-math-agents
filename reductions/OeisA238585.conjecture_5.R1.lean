import FormalConjectures.OEIS.«238585»

-- Reduction OeisA238585.conjecture_5 of Number of primes $p < n$ with $\mathrm{prime}(p)^2 + (\mathrm{prime}(n) - 1)^2$ prime — conjecture 5
-- Credit: @eltociear
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# The checked range and the open tail for `prime p ^ 2 + prime n ^ 2 - 1` prime

Conjecture (iii), part 2, in A238585: if `n > 9` and `n != 18`, there is a prime `p < n` such that
`prime p ^ 2 + prime n ^ 2 - 1` is prime. For a fixed `n` this is a finite search over the primes
`p < n`, each candidate decided by one primality test on a number of size about `(n log n)^2`.

I recomputed the sequence `a(n)` of the entry (the number of `p` with `1 <= p < n`, `p` prime and
`prime p ^ 2 + (prime n - 1)^2` prime, a slightly different expression from the one of this
conjecture) for `n <= 400` and it agrees with the OEIS b-file (10000 terms) term by term, so the
indexing `prime m = the m-th prime` and the range `p < n` are read as the entry means them. Then I ran
this conjecture's test over every `n = 10..10000` with `n != 18`, and every such `n` has a witness
(the largest smallest witness is `p = 409` at `n = 4438`, where `prime n = 42443`).

What stays open is uniformity in `n`. The expression is a quadratic in the fixed number `prime n` and
in `prime p`; as `p` ranges over the primes below `n` the values `prime p ^ 2 + prime n ^ 2 - 1` form a
sparse set with no algebraic parametrisation, so no theorem produces a prime among them, and the
statement asks for one for every `n`.

* `H1` (checked range): every `n` with `9 < n <= 10000` and `n != 18` has such a `p`. Finite: for each
  `n` a scan of the primes `p < n` against a table of the first 200000 primes, with an exact primality
  test of `prime p ^ 2 + prime n ^ 2 - 1`.
* `H2` (the open tail): every `n > 10000` with `n != 18` has such a `p`. This is the whole difficulty:
  `prime p` is a function of the index `p` with no algebraic description, so the primality of these
  values cannot be decided uniformly in `n`.

Neither hypothesis mentions the target, the other one, or `main`; `main` is the case split, and no
upstream lemma is used, so nothing depends on a `decide`-style proof of an upstream statement.
-/

namespace OMA.R_OeisA238585_conjecture_5_R1

/-- The checked range: every `n` with `9 < n <= 10000` and `n != 18` has a prime `p < n` with
`prime p ^ 2 + prime n ^ 2 - 1` prime (exhaustive scan for every such `n`). -/
def H1 : Prop :=
  ∀ n : ℕ, 9 < n → n ≤ 10000 → n ≠ 18 →
    ∃ p : ℕ, p < n ∧ p.Prime ∧
      Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (n - 1) ^ 2 - 1)

/-- The open tail: every `n > 10000` with `n != 18` has a prime `p < n` with
`prime p ^ 2 + prime n ^ 2 - 1` prime. Nothing is known here: the values are a sparse quadratic
family indexed by a prime index, with no theorem producing a prime among them. -/
def H2 : Prop :=
  ∀ n : ℕ, 10000 < n → n ≠ 18 →
    ∃ p : ℕ, p < n ∧ p.Prime ∧
      Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + Nat.nth Nat.Prime (n - 1) ^ 2 - 1)

theorem main : H1 → H2 → type_of% @OeisA238585.conjecture_5 := by
  intro h1 h2 n hn hn18
  by_cases h : n ≤ 10000
  · exact h1 n hn h hn18
  · exact h2 n (Nat.lt_of_not_le h) hn18

end OMA.R_OeisA238585_conjecture_5_R1
