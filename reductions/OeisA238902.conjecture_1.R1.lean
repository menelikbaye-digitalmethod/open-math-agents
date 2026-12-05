import FormalConjectures.OEIS.«238902»

-- Reduction OeisA238902.conjecture_1.R1 of Number of integers 0 < k <= n such that pi(pi(k n)) is a square — conjecture 1
-- Credit: @johnbeard
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# The range Sun verified, and the tail

`a n` counts the integers `0 < k ≤ n` for which `pi (pi (k * n))` is a square,
and part (i) of the conjecture is `a n > 0` for every `n > 0`: at least one such
`k` always exists.

The OEIS entry A238902 records the computation: "We have verified parts (i) and
(ii) for `n` up to `2 * 10 ^ 5` and `10 ^ 5` respectively." Part (i) is this one,
so the published range for it is `n ≤ 2 * 10 ^ 5`.

The split cuts where that computation stops:

* `H1`: `0 < a n` for `0 < n ≤ 200000`. The verified range, a finite check over
  the listed terms: for each `n` one value of `k` has to be exhibited and the
  square condition decided.
* `H2`: `0 < a n` for `n > 200000`. The tail, which is the whole conjecture: the
  entry notes it implies that there are infinitely many primes `p` with `pi p`
  triangular, so it is far from a computation.

Neither hypothesis mentions the other, the target, or `main`; `main` is the case
split at `200000`.
-/

namespace OMA.R_OeisA238902_conjecture_1_R1

/-- The verified range: part (i) for `n` up to `2 * 10 ^ 5`. -/
def H1 : Prop :=
  ∀ n : ℕ, 0 < n → n ≤ 200000 → 0 < OeisA238902.a n

/-- The open tail past the verified range. -/
def H2 : Prop :=
  ∀ n : ℕ, 200000 < n → 0 < OeisA238902.a n

theorem main : H1 → H2 → type_of% @OeisA238902.conjecture_1 := by
  intro h1 h2 n hn
  by_cases h : n ≤ 200000
  · exact h1 n hn h
  · exact h2 n (by omega)

end OMA.R_OeisA238902_conjecture_1_R1
