import FormalConjectures.OEIS.«234809»

-- Reduction OeisA234809.conjecture of Number of integers $0 < k < n$ such that $p = k + \phi(n - k)$ and $2(n - p) + 1$ is prime
-- Credit: @eltociear
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# The checked range and the open tail for `k + phi (n - k)`

Conjecture in A234809: `a(n) > 0` for every `n > 2`, where `a(n)` counts the `0 < k < n` with
`p = k + phi (n - k)` prime and `2 * (n - p) + 1` prime (`Nat.totient` is `phi`).

For a fixed `n` this is a finite search over `k = 1 .. n - 1`: one totient table up to `n` and two
exact primality tests per candidate, both numbers being below `2 * n`.

I recomputed the sequence `a(n)` of the entry for `n <= 400` and it agrees with the OEIS b-file
(10000 terms) term by term, so `p = k + phi (n - k)` and the second condition `2 * (n - p) + 1` are
read as the entry means them. Then I ran the search over every `n = 3 .. 4000`: `a(n) > 0` for every
`n` there. Small `n` have few representations (`a(3) = 1`, from `k = 1`, `p = 1 + phi 2 = 2`,
`2 * (3 - 2) + 1 = 3`), and a typical witness further out is `n = 4000`, `k = 19`:
`phi 3981 = 2652`, `p = 2671` is prime and `2 * (4000 - 2671) + 1 = 2659` is prime.

What stays open is uniformity in `n`. `phi (n - k)` jumps with the factorisation of `n - k`, so
`k + phi (n - k)` is not a polynomial in `n` and not even a linear function of `n - k`; the second
condition then asks about `2 * (n - p) + 1`, which is again a totient-dependent number. No theorem
produces a prime of this shape for every `n`; even the case `k = 1`, which asks for `1 + phi (n - 1)`
prime, is open.

* `H1` (checked range): `a(n) > 0` for every `n` with `2 < n <= 4000`. Finite: an exhaustive scan of
  `k = 1 .. n - 1` for every such `n`, with one totient table and two exact primality tests per
  candidate.
* `H2` (the open tail): `a(n) > 0` for every `n > 4000`. This is the whole difficulty: `phi` has no
  algebraic description, so the prime values of `k + phi (n - k)` and of `2 * (n - k - phi (n - k)) + 1`
  cannot be produced uniformly in `n`.

Neither hypothesis mentions the target, the other one, or `main`; `main` is the case split, and no
upstream lemma is used, so nothing depends on a `decide`-style proof of an upstream statement.
-/

namespace OMA.R_OeisA234809_conjecture_R1

/-- The checked range: `a(n) > 0` for every `n` with `2 < n <= 4000` (exhaustive scan of
`k = 1 .. n - 1` for every such `n`). -/
def H1 : Prop :=
  ∀ n : ℕ, 2 < n → n ≤ 4000 → 0 < OeisA234809.a n

/-- The open tail: `a(n) > 0` for every `n > 4000`. Nothing is known here: `phi (n - k)` depends on
the factorisation of `n - k`, so neither `k + phi (n - k)` nor `2 * (n - k - phi (n - k)) + 1` is a
form whose prime values a theorem can supply for every `n`. -/
def H2 : Prop :=
  ∀ n : ℕ, 4000 < n → 0 < OeisA234809.a n

theorem main : H1 → H2 → type_of% @OeisA234809.conjecture := by
  intro h1 h2 n hn
  by_cases h : n ≤ 4000
  · exact h1 n hn h
  · exact h2 n (Nat.lt_of_not_le h)

end OMA.R_OeisA234809_conjecture_R1
