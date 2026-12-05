import Mathlib

/-!
# OEIS A195329: Records of A195325 (least n-gap primes)

Source: https://oeis.org/A195329
Credit: @lightsmite

A195325(n) is the least prime `p` such that there is no prime strictly between `n*p` and `n*q`,
where `q` is the next prime after `p` (such a prime always exists, as noted in A195325).
A195329 lists the records of A195325: 2, 59, 71, 149, 191, 641, 809, 3371, ...
Vladimir Shevelev (Sep 15 2011): "Conjecture. For n>=2, all terms are in A001359" (the lesser of
twin primes), a weaker form of his conjecture in A195325.

Formalization notes: offset 1 for both sequences. `nextPrime p` is the least prime `> p`;
`IsGap n p` says `p` is prime and no prime `r` satisfies `n*p < r < n * nextPrime p`; `a n` is
A195325(n), the least such `p`. A record is a strict record: `a m > a k` for all `1 ≤ k < m`. The
first record is `a 1 = 2` (index 1); every later record has index `m ≥ 2`, and conversely every
record index `m ≥ 2` gives a term A195329(n) with `n ≥ 2`. So the conjecture is stated as: for every
`m ≥ 2` such that `a m` is a strict record, `a m` and `a m + 2` are both prime. The definitions
reproduce the 14 listed data terms (checked numerically on A195325(1..60)).
-/

namespace OMA.S_oeis_a195329

/-- The least prime greater than `p`. -/
noncomputable def nextPrime (p : ℕ) : ℕ := sInf {q : ℕ | p < q ∧ q.Prime}

/-- `p` is an `n`-gap prime: no prime lies strictly between `n*p` and `n*q`, `q` the next prime. -/
def IsGap (n p : ℕ) : Prop :=
  p.Prime ∧ ∀ r : ℕ, n * p < r → r < n * nextPrime p → ¬ r.Prime

/-- A195325(n): the least `n`-gap prime. -/
noncomputable def a (n : ℕ) : ℕ := sInf {p : ℕ | IsGap n p}

theorem main : ∀ m : ℕ, 2 ≤ m → (∀ k : ℕ, 1 ≤ k → k < m → a k < a m) →
    (a m).Prime ∧ (a m + 2).Prime := by
  sorry

end OMA.S_oeis_a195329
