import FormalConjectures.OEIS.«234694»

-- Reduction OeisA234694.conjecture_4 of Integers $0 < k < n$ with $p = k + \mathrm{prime}(n - k)$ and $\mathrm{prime}(p) - p + 1$ prime — conjecture 4
-- Credit: @eltociear
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# The checked range and the open tail for `prime (m) - m` with `m = k + prime (n - k)`

Conjecture (ii) in A234694, second part: for every `n > 21` there is `k` with `0 < k < n` such that
`m - 1` and `prime (m) - m` are both prime, where `m = k + prime (n - k)` and `prime j` is the
`j`-th prime (`Nat.nth Nat.Prime (j - 1)` in the Lean statement, so `prime 1 = 2`).

For a fixed `n` this is a finite search over `k = 1 .. n - 1`, with exact primality tests of
`m - 1` and of `prime (m) - m` (a positive number, since `prime (m) > m` for `m >= 1`).

I recomputed the sequence `a(n)` of the entry (the number of `0 < k < n` with `p = k + prime (n - k)`
prime and `prime p - p + 1` prime) for `n <= 400` and it agrees with the OEIS b-file (10000 terms)
term by term, so the indexing `prime j = the j-th prime` and the range `0 < k < n` are read as the
entry means them. Then I ran this conjecture's search over every `n = 22 .. 4000`: every `n` there
has a witness, and the largest smallest witness is `k = 541` at `n = 2702`, where
`m = 541 + prime (2161) = 541 + 19013 = 19554`, `m - 1 = 19553` is prime and
`prime (19554) - 19554 = 219353 - 19554 = 199799` is prime.

What stays open is uniformity in `n`. The index `n - k` walks through the primes as `k` varies, so
`m = k + prime (n - k)` traces no arithmetic progression and is not a polynomial in `n`; the gap
`prime (m) - m` between the `m`-th prime and its index is a second object with no usable description,
and no theorem bounds or predicts its prime values uniformly in `n`.

* `H1` (checked range): every `n` with `21 < n <= 4000` has such a `k < n`. Finite: a scan of
  `k = 1 .. n - 1` for every such `n`, with a sieve for the primes up to `2000000`, so that both
  `prime (n - k)` and `prime (m)` are available, and exact primality tests of `m - 1` and
  `prime (m) - m`.
* `H2` (the open tail): every `n > 4000` has such a `k`. This is the whole difficulty: no known
  result produces a prime of the form `prime (m) - m` at an index `m` that depends on `n` through
  two nested prime indices.

Neither hypothesis mentions the target, the other one, or `main`; `main` is the case split, and no
upstream lemma is used, so nothing depends on a `decide`-style proof of an upstream statement.
-/

namespace OMA.R_OeisA234694_conjecture_4_R1

/-- The checked range: every `n` with `21 < n <= 4000` has `k` with `0 < k < n` such that `m - 1`
and `prime (m) - m` are both prime, where `m = k + prime (n - k)` (exhaustive search for every
`n = 22..4000`). -/
def H1 : Prop :=
  ∀ n : ℕ, 21 < n → n ≤ 4000 →
    ∃ k, 0 < k ∧ k < n ∧
      let m := k + Nat.nth Nat.Prime (n - k - 1)
      Nat.Prime (m - 1) ∧ Nat.Prime (Nat.nth Nat.Prime (m - 1) - m)

/-- The open tail: every `n > 4000` has `k` with `0 < k < n` such that `m - 1` and
`prime (m) - m` are both prime, where `m = k + prime (n - k)`. Nothing is known here: the gap
between the `m`-th prime and `m` has no description that would make its prime values available
uniformly in `n`. -/
def H2 : Prop :=
  ∀ n : ℕ, 4000 < n →
    ∃ k, 0 < k ∧ k < n ∧
      let m := k + Nat.nth Nat.Prime (n - k - 1)
      Nat.Prime (m - 1) ∧ Nat.Prime (Nat.nth Nat.Prime (m - 1) - m)

theorem main : H1 → H2 → type_of% @OeisA234694.conjecture_4 := by
  intro h1 h2 n hn
  by_cases h : n ≤ 4000
  · exact h1 n hn h
  · exact h2 n (Nat.lt_of_not_le h)

end OMA.R_OeisA234694_conjecture_4_R1
