import FormalConjectures.OEIS.«233544»

-- Reduction OeisA233544.conjecture_1.R1 of Number of ways to write n = k^2 + m with k > 0 and m >= k^2 such that sigma(k^2) + phi(m) is prime
-- Credit: @johnbeard
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Where Sun's sigma-plus-totient prime count stops being computed

`OeisA233544.a n` counts the `k` with `k > 0` and `2 * k ^ 2 <= n` for which
`sigma (k ^ 2) + phi (n - k ^ 2)` is prime, and conjecture (i) is that this count
is positive for every `n > 1`. It is stronger than the conjecture of A232270, and
nothing about it is proved.

The OEIS entry A233544 records several computations, all for part (i):

* Zhi-Wei Sun states that he verified it for `n` up to `10 ^ 8`.
* Charles R Greathouse IV verified it to `3 * 10 ^ 9`.
* Jud McCranie states that there are no counterexamples below `5.12 * 10 ^ 10`.

The split below cuts the statement at Sun's own recorded range, the first of the
three:

* `H1` is the published range, `a n > 0` for `1 < n <= 10 ^ 8`. Discharging it is a
  finite computation of the count at each `n` in the range, not an argument.
* `H2` is the open tail, `a n > 0` for `n > 10 ^ 8`. This carries the content: it
  asks for a `k` making `sigma (k ^ 2) + phi (n - k ^ 2)` prime at every large `n`,
  which is a prime-representation statement of Goldbach type with no argument
  available. The later comments push the computed range to `3 * 10 ^ 9` and
  `5.12 * 10 ^ 10` without changing the shape of the tail.

Neither hypothesis mentions the other, the target, or `main`; `main` is the case
split at `10 ^ 8`.
-/

namespace OMA.R_OeisA233544_conjecture_1_R1

/-- The published range: Sun records that he verified part (i) for `n` up to
`10 ^ 8`. -/
def H1 : Prop :=
  ∀ n : ℕ, 1 < n → n ≤ 10 ^ 8 → 0 < OeisA233544.a n

/-- The open tail: nothing is proved past the computed range. -/
def H2 : Prop :=
  ∀ n : ℕ, 10 ^ 8 < n → 0 < OeisA233544.a n

theorem main : H1 → H2 → type_of% @OeisA233544.conjecture_1 := by
  intro h1 h2 n hn
  by_cases h : n ≤ 10 ^ 8
  · exact h1 n hn h
  · exact h2 n (by omega)

end OMA.R_OeisA233544_conjecture_1_R1
