import Mathlib

/-!
# OEIS A195325: Least n-gap prime

Source: https://oeis.org/A195325
Credit: Sudharsan Rajendiran

A195325(n) is the least prime `p` such that there is no prime strictly between `n*p` and `n*q`,
where `q` is the next prime after `p`. Vladimir Shevelev conjectured (Sep 15 2011) that for `n ≥ 2`,
`a(n)` is the lesser of a pair of twin primes (A001359).

Conventions: offset 1. `nextPrime p` is the least prime `> p`; `IsGap n p` says `p` is prime and no
prime `r` satisfies `n*p < r < n * nextPrime p`; `a n` is the least such `p` (such a prime always
exists, as noted in the entry). The conjecture is stated as: `a n` and `a n + 2` are both prime for
every `n ≥ 2`. The definition reproduces the first 40 terms of the b-file (checked numerically).
-/

namespace OMA.S_oeis_a195325

/-- The least prime greater than `p`. -/
noncomputable def nextPrime (p : ℕ) : ℕ := sInf {q : ℕ | p < q ∧ q.Prime}

/-- `p` is an `n`-gap prime: no prime lies strictly between `n*p` and `n*q`, `q` the next prime. -/
def IsGap (n p : ℕ) : Prop :=
  p.Prime ∧ ∀ r : ℕ, n * p < r → r < n * nextPrime p → ¬ r.Prime

/-- A195325(n): the least `n`-gap prime. -/
noncomputable def a (n : ℕ) : ℕ := sInf {p : ℕ | IsGap n p}

theorem main : ∀ n : ℕ, 2 ≤ n → (a n).Prime ∧ (a n + 2).Prime := by
  sorry

end OMA.S_oeis_a195325
