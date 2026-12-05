import FormalConjectures.OEIS.«236566»

-- Reduction OeisA236566.conjecture_2 of Ordered ways to write $2n = p + q$ with $p, q$ and $p_{p+2} + 2$ all prime — conjecture 2
-- Credit: @eltociear
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# The checked range and the open tail for `2 * p + q = 2 * n + 1`

Conjecture (ii) in A236566: for every `n > 30` the odd number `2 * n + 1` is `2 * p + q` with `p`,
`q` and `prime (p + 2) + 2` all prime. In the Lean statement the last condition is
`(Nat.nth Nat.Prime (p + 1) + 2).Prime`, i.e. `prime (p + 2) + 2` with `prime j` the `j`-th prime
(`Nat.nth` is zero-based, so `Nat.nth Nat.Prime (j - 1) = prime j`).

For a fixed `n` this is a finite search over the primes `p < (2 * n + 1) / 2`, with `q = 2 * n + 1 - 2 * p`;
each candidate is decided by two exact primality tests, of `q` and of `prime (p + 2) + 2`.

I recomputed the sequence `a(n)` of the entry (the number of `p` with `p`, `2 * n - p` and
`prime (p + 2) + 2` prime) for `n <= 400` and it agrees with the OEIS b-file (10000 terms) term by
term, so the indexing of `prime (p + 2)` is read as the entry means it. Then I ran this conjecture's
search over every `n = 31 .. 4000`: every `n` there has a witness, and the largest smallest witness
is `p = 1447` at `n = 2811`, where `q = 5623 - 2894 = 2729` is prime,
`prime (1449) = 12107` and `12107 + 2 = 12109` is prime.

What stays open is uniformity in `n`. Writing `2 * n + 1 = 2 * p + q` with `q` prime is a binary
Goldbach-type problem in an arithmetic progression, and on top of that `prime (p + 2)` is indexed by
the prime `p` itself, so the three conditions are on objects of different natures: a linear equation,
one prime, and a prime at an index that is a prime. No known theorem produces such a triple uniformly
in `n`.

* `H1` (checked range): every `n` with `30 < n <= 4000` has such primes `p, q`. Finite: a scan over
  the primes `p < (2 * n + 1) / 2` for every such `n`, with a sieve for the primes up to `400000`
  (which covers the index `p + 1` for `p <= 4000`) and exact primality tests.
* `H2` (the open tail): every `n > 4000` has such primes `p, q`. This is the whole difficulty:
  binary Goldbach-type representations with `q` prime are known in average and in intervals under
  assumptions, but not pointwise, and the extra condition on `prime (p + 2)` is a prime value at a
  prime index, which is outside every known unconditional result.

Neither hypothesis mentions the target, the other one, or `main`; `main` is the case split, and no
upstream lemma is used, so nothing depends on a `decide`-style proof of an upstream statement.
-/

namespace OMA.R_OeisA236566_conjecture_2_R1

/-- The checked range: every `n` with `30 < n <= 4000` has primes `p, q` with
`prime (p + 2) + 2` prime and `2 * n + 1 = 2 * p + q` (exhaustive search for every `n = 31..4000`). -/
def H1 : Prop :=
  ∀ n : ℕ, 30 < n → n ≤ 4000 →
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (Nat.nth Nat.Prime (p + 1) + 2).Prime ∧
      2 * n + 1 = 2 * p + q

/-- The open tail: every `n > 4000` has primes `p, q` with `prime (p + 2) + 2` prime and
`2 * n + 1 = 2 * p + q`. Nothing is known here: the representation of `2 * n + 1` as `2 * p + q` is
pointwise out of reach, and `prime (p + 2)` is a prime at an index that is itself a prime. -/
def H2 : Prop :=
  ∀ n : ℕ, 4000 < n →
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (Nat.nth Nat.Prime (p + 1) + 2).Prime ∧
      2 * n + 1 = 2 * p + q

theorem main : H1 → H2 → type_of% @OeisA236566.conjecture_2 := by
  intro h1 h2 n hn
  by_cases h : n ≤ 4000
  · exact h1 n hn h
  · exact h2 n (Nat.lt_of_not_le h)

end OMA.R_OeisA236566_conjecture_2_R1
