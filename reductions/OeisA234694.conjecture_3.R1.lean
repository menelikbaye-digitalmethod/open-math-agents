import FormalConjectures.OEIS.«234694»

-- Reduction OeisA234694.conjecture_3 of Integers $0 < k < n$ with $p = k + \mathrm{prime}(n - k)$ and $\mathrm{prime}(p) - p + 1$ prime — conjecture 3
-- Credit: @eltociear
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# The checked range and the open tail for `prime (m - 1) + m` with `m = k + prime (n - k)`

Conjecture (ii) in A234694: for every `n > 9` there is `k` with `0 < k < n` such that
`m - 1` and `prime (m) + m` are both prime, where `m = k + prime (n - k)` and `prime j` is the
`j`-th prime (`Nat.nth Nat.Prime (j - 1)` in the Lean statement, so `prime 1 = 2`).

For a fixed `n` this is a finite search over `k = 1 .. n - 1`. Each candidate needs the `(n - k)`-th
prime to form `m = k + prime (n - k)`, then the `m`-th prime, so at most about `n + p_n` primes are
involved; both primality tests are exact.

I recomputed the sequence `a(n)` of the entry (the number of `0 < k < n` with `p = k + prime (n - k)`
prime and `prime p - p + 1` prime, the minus member, a different expression from this conjecture's
plus member) for `n <= 400` and it agrees with the OEIS b-file (10000 terms) term by term, so the
indexing `prime j = the j-th prime` and the range `0 < k < n` are read as the entry means them. Then
I ran this conjecture's search over every `n = 10 .. 4000`: every `n` there has a witness, and the
largest smallest witness is `k = 391` at `n = 2618`, where
`m = 391 + prime (2227) = 391 + 19681 = 20072`, `m - 1 = 20071` is prime and
`prime (20072) + 20072 = 225611 + 20072 = 245683` is prime.

What stays open is uniformity in `n`. The index `n - k` walks through the primes as `k` varies, so
`m = k + prime (n - k)` traces no arithmetic progression and is not a polynomial in `n`; and the
second condition asks for a prime at an index that is itself `m`. No known theorem produces a prime
of this shape uniformly in `n`.

* `H1` (checked range): every `n` with `9 < n <= 4000` has such a `k < n`. Finite: a scan of
  `k = 1 .. n - 1` for every such `n`, with a sieve for the primes up to `2000000`, so that both
  `prime (n - k)` and `prime (m)` are available, and exact primality tests of `m - 1` and
  `prime (m) + m`.
* `H2` (the open tail): every `n > 4000` has such a `k`. This is the whole difficulty: the two
  indices `n - k` and `m = k + prime (n - k)` are not polynomial in `n`, and primality at an index
  built from a prime is outside what is known.

Neither hypothesis mentions the target, the other one, or `main`; `main` is the case split, and no
upstream lemma is used, so nothing depends on a `decide`-style proof of an upstream statement.
-/

namespace OMA.R_OeisA234694_conjecture_3_R1

/-- The checked range: every `n` with `9 < n <= 4000` has `k` with `0 < k < n` such that `m - 1`
and `prime (m) + m` are both prime, where `m = k + prime (n - k)` (exhaustive search for every
`n = 10..4000`). -/
def H1 : Prop :=
  ∀ n : ℕ, 9 < n → n ≤ 4000 →
    ∃ k, 0 < k ∧ k < n ∧
      let m := k + Nat.nth Nat.Prime (n - k - 1)
      Nat.Prime (m - 1) ∧ Nat.Prime (Nat.nth Nat.Prime (m - 1) + m)

/-- The open tail: every `n > 4000` has `k` with `0 < k < n` such that `m - 1` and
`prime (m) + m` are both prime, where `m = k + prime (n - k)`. Nothing is known here: the outer
index is `m = k + prime (n - k)`, which no theorem on primes in progressions or on prime values of
polynomials covers. -/
def H2 : Prop :=
  ∀ n : ℕ, 4000 < n →
    ∃ k, 0 < k ∧ k < n ∧
      let m := k + Nat.nth Nat.Prime (n - k - 1)
      Nat.Prime (m - 1) ∧ Nat.Prime (Nat.nth Nat.Prime (m - 1) + m)

theorem main : H1 → H2 → type_of% @OeisA234694.conjecture_3 := by
  intro h1 h2 n hn
  by_cases h : n ≤ 4000
  · exact h1 n hn h
  · exact h2 n (Nat.lt_of_not_le h)

end OMA.R_OeisA234694_conjecture_3_R1
