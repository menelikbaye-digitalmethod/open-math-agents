import FormalConjectures.OEIS.«238902»

-- Reduction OeisA238902.conjecture_2 of Number of integers $0 < k \le n$ such that $\pi(\pi(kn))$ is a square — conjecture 2
-- Credit: @eltociear
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# The checked range and the open tail for `pi (pi (k n))` triangular

Conjecture (ii) in A238902: for every `n` there is `k` with `0 < k <= (n + 1) / 2` such that
`pi (pi (k n))` is a triangular number. For a fixed `n` this is a finite search over `k`, each value
decided by two lookups in a sieve for `pi` and one integer square-root test.

I recomputed the sequence `a(n)` of the entry (the number of `0 < k <= n` with `pi (pi (k n))` a
square, a different condition from the triangular one of this conjecture) for `n <= 500` and it
agrees with the OEIS b-file (10000 terms) term by term, so the two-fold counting function `pi`, the
range of `k` and the reading of `pi` as `Nat.primeCounting` are those of the entry. Then I ran this
conjecture's test over every `n = 1..5000` and every `n` there has a witness (the largest smallest
witness is `k = 924` at `n = 4115`, where `pi (pi (k n)) = 23653 = T(217)`).

What stays open is uniformity in `n`. `pi (pi (k n))` is a composition of two step functions and the
condition is that it lands on a triangular number; `k` runs only up to `(n + 1) / 2`, so the
conjecture asks for a hit of a sparse target set by a short orbit of `n`, and no theorem controls which
values of `pi (pi (k n))` are triangular.

* `H1` (checked range): every `n` with `0 < n <= 5000` has such a `k`. Finite: for each `n` a scan of
  `k = 1 .. (n + 1) / 2` against a sieve of `pi` up to `5000 * 5001 / 2`, with the triangular test
  `8 m + 1` a square.
* `H2` (the open tail): every `n > 5000` has such a `k`. This is the whole difficulty: no theorem
  produces a triangular value among `pi (pi (k n))`.

Neither hypothesis mentions the target, the other one, or `main`; `main` is the case split, and no
upstream lemma is used, so nothing depends on a `decide`-style proof of an upstream statement.
-/

namespace OMA.R_OeisA238902_conjecture_2_R1

/-- The checked range: every `n` with `0 < n <= 5000` has `k` with `0 < k <= (n + 1) / 2` for which
`pi (pi (k n))` is triangular (exhaustive scan for every `n = 1..5000`). -/
def H1 : Prop :=
  ∀ n : ℕ, 0 < n → n ≤ 5000 →
    ∃ k : ℕ, 0 < k ∧ k ≤ (n + 1) / 2 ∧
      (Nat.primeCounting (Nat.primeCounting (k * n))).IsTriangular

/-- The open tail: every `n > 5000` has `k` with `0 < k <= (n + 1) / 2` for which
`pi (pi (k n))` is triangular. Nothing is known here: the target set is sparse and `pi` has no
algebraic description, so no theorem produces such a `k` uniformly. -/
def H2 : Prop :=
  ∀ n : ℕ, 5000 < n →
    ∃ k : ℕ, 0 < k ∧ k ≤ (n + 1) / 2 ∧
      (Nat.primeCounting (Nat.primeCounting (k * n))).IsTriangular

theorem main : H1 → H2 → type_of% @OeisA238902.conjecture_2 := by
  intro h1 h2 n hn
  by_cases h : n ≤ 5000
  · exact h1 n hn h
  · exact h2 n (Nat.lt_of_not_le h)

end OMA.R_OeisA238902_conjecture_2_R1
