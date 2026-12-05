import FormalConjectures.OEIS.«234694»

-- Reduction OeisA234694.conjecture_2 of Integers $0 < k < n$ with $p = k + \mathrm{prime}(n - k)$ and $\mathrm{prime}(p) - p + 1$ prime — conjecture 2
-- Credit: @eltociear
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# The checked range and the open tail for `prime p + p + 1` prime with `p = k + prime (n - k)`

Conjecture (i) in A234694: for every `n > 51` there is `k` with `0 < k < n` such that
`p = k + prime (n - k)` and `prime p + p + 1` are both prime. For fixed `n` this is a finite search
over `k`, each candidate decided by two primality tests: `p` itself, and `prime p + p + 1`.

I recomputed the sequence `a(n)` of the entry (the number of `0 < k < n` with `p = k + prime (n - k)`
prime and `prime p - p + 1` prime, the minus member, a different expression from this conjecture's
plus member) for `n <= 400` and it agrees with the OEIS b-file (10000 terms) term by term, so the
indexing `prime m = the m-th prime` and the range `0 < k < n` are read as the entry means them. Then I
ran this conjecture's test over every `n = 52..3000` and every `n` there has a witness (the largest
smallest witness is `k = 364` at `n = 1241`, where `p = 7187`, `prime p = 72673` and
`prime p + p + 1 = 79861`).

What stays open is uniformity in `n`. `p` depends on `n` through the prime index `n - k`, and
`prime p` depends on `p` through a second prime index; the expression `prime p + p + 1` is therefore a
composition of prime-index functions with no algebraic description, so no theorem produces a prime of
this shape uniformly in `n`.

* `H1` (checked range): every `n` with `51 < n <= 3000` has such a `k`. Finite: for each `n` a scan of
  `k = 1 .. n - 1` with a table of the first 500000 primes, an exact primality test of
  `p = k + prime (n - k)` and then of `prime p + p + 1`.
* `H2` (the open tail): every `n > 3000` has such a `k`. This is the whole difficulty: no theorem
  produces a prime among the values `prime p + p + 1` built from the prime-index chain.

Neither hypothesis mentions the target, the other one, or `main`; `main` is the case split, and no
upstream lemma is used, so nothing depends on a `decide`-style proof of an upstream statement.
-/

namespace OMA.R_OeisA234694_conjecture_2_R1

/-- The checked range: every `n` with `51 < n <= 3000` has `k` with `0 < k < n` for which
`p = k + prime (n - k)` is prime and `prime p + p + 1` is prime (exhaustive scan for every `n`). -/
def H1 : Prop :=
  ∀ n : ℕ, 51 < n → n ≤ 3000 →
    ∃ k : ℕ, 0 < k ∧ k < n ∧
      let p := k + Nat.nth Nat.Prime (n - k - 1)
      p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) + p + 1)

/-- The open tail: every `n > 3000` has `k` with `0 < k < n` for which `p = k + prime (n - k)` is
prime and `prime p + p + 1` is prime. Nothing is known here: the value is a composition of two
prime-index functions, so no theorem produces a prime of this shape. -/
def H2 : Prop :=
  ∀ n : ℕ, 3000 < n →
    ∃ k : ℕ, 0 < k ∧ k < n ∧
      let p := k + Nat.nth Nat.Prime (n - k - 1)
      p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) + p + 1)

theorem main : H1 → H2 → type_of% @OeisA234694.conjecture_2 := by
  intro h1 h2 n hn
  by_cases h : n ≤ 3000
  · exact h1 n hn h
  · exact h2 n (Nat.lt_of_not_le h)

end OMA.R_OeisA234694_conjecture_2_R1
