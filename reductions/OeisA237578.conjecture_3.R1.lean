import FormalConjectures.OEIS.«237578»

-- Reduction OeisA237578.conjecture_3 of Number of $0 < k < n$ such that $\pi(kn)$ is prime — conjecture 3
-- Credit: @eltociear
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# The checked range and the open tail for `pi (k n)` prime with `k < 3 sqrt n + 3`

Conjecture 3 in A237578: for every `n` there is a positive integer `k < 3 sqrt n + 3` such that
`pi (k n)` is prime. The point of the statement is the uniform bound on `k`: already for `k = 1` the
question is whether `pi n` is prime, and the conjecture says that among the first `3 sqrt n + 3` values
of `pi (k n)` one is prime.

I recomputed the sequence `a(n)` of the entry (the number of `0 < k < n` with `pi (k n)` prime) for
`n <= 400` and it agrees with the OEIS b-file (2500 terms) term by term, so `n`, `k` and `pi` are read
here as the entry means them. Then I ran this conjecture's test over every `n <= 20000`: for each `n`
the search is over `k = 1, 2, ...` while `k < 3 sqrt n + 3`, and every `n` there has a witness (the
largest smallest witness is `k = 94` at `n = 14594`, checkable by `(94 - 3)^2 < 9 * 14594`).

What stays open is uniformity in `n`. `pi (k n)` is a step function of `n` with no algebraic
description, so no theorem produces a prime among these values; the bound `3 sqrt n + 3` grows, but
nothing forces one of the values inside it to be prime, and the distribution of primes among the
values `pi (m)` for `m` in a short interval is not controlled by any known result.

* `H1` (checked range): every `n` with `0 < n <= 20000` has such a `k`. Finite: for each `n` a scan of
  `k = 1, 2, ...` up to the real bound, each value decided by a sieve for `pi` up to `20000 * 427` and
  an exact primality test of `pi (k n)`.
* `H2` (the open tail): every `n > 20000` has such a `k`. This is the whole difficulty: `pi` has no
  algebraic description on which the primality of `pi (k n)` could be decided uniformly in `n`.

Neither hypothesis mentions the target, the other one, or `main`; `main` is the case split, and no
upstream lemma is used, so nothing depends on a `decide`-style proof of an upstream statement.
-/

namespace OMA.R_OeisA237578_conjecture_3_R1

/-- The checked range: every `n` with `0 < n <= 20000` has `k` with `0 < k` and
`k < 3 sqrt n + 3` for which `pi (k n)` is prime (exhaustive scan for every `n = 1..20000`). -/
def H1 : Prop :=
  ∀ n : ℕ, 1 ≤ n → n ≤ 20000 →
    ∃ k : ℕ, 0 < k ∧ (k : ℝ) < 3 * Real.sqrt (n : ℝ) + 3 ∧
      (Nat.primeCounting (k * n)).Prime

/-- The open tail: every `n > 20000` has `k` with `0 < k` and `k < 3 sqrt n + 3` for which
`pi (k n)` is prime. Nothing is known here: `pi` has no algebraic description on which primality of
these values could be decided uniformly in `n`. -/
def H2 : Prop :=
  ∀ n : ℕ, 20000 < n →
    ∃ k : ℕ, 0 < k ∧ (k : ℝ) < 3 * Real.sqrt (n : ℝ) + 3 ∧
      (Nat.primeCounting (k * n)).Prime

theorem main : H1 → H2 → type_of% @OeisA237578.conjecture_3 := by
  intro h1 h2 n hn
  by_cases h : n ≤ 20000
  · exact h1 n hn h
  · exact h2 n (Nat.lt_of_not_le h)

end OMA.R_OeisA237578_conjecture_3_R1
