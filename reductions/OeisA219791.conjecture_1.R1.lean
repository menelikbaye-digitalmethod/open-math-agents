import FormalConjectures.OEIS.«219791»

-- Reduction OeisA219791.conjecture_1.R1 of Partitions of n into x + y with (xy)^2 + 1 prime — conjecture 1
-- Credit: @johnbeard
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# The searched range, and the tail

`a n` counts the `1 ≤ x ≤ n / 2` for which `(x (n - x)) ^ 2 + 1` is prime, and the
conjecture is `a n > 0` for every `n > 0` other than `1`, `6`, `16` and `24`.

The OEIS entry A219791 states: "This conjecture has been verified for `n` up to
`10 ^ 7`. It implies that there are infinitely many primes of the form `x ^ 2 + 1`."

* `H1`: the statement for `0 < n ≤ 10 ^ 7`, with the four exceptional `n`
  excluded, which is the verified range. A finite check over `n / 2` values of
  `x` per `n`, each one decidable.
* `H2`: the statement for `n > 10 ^ 7`. The tail, kept with the same four
  exclusions so that both branches have exactly the target's hypotheses. The
  entry's own remark shows why the tail is the whole difficulty: the conjecture
  implies the infinitude of primes `x ^ 2 + 1`, which is open, so `H2` cannot be
  reached by extending the search.

Neither hypothesis mentions the other, the target, or `main`; `main` is the case
split at `10 ^ 7`.
-/

namespace OMA.R_OeisA219791_conjecture_1_R1

/-- The verified range: the conjecture checked for `n` up to `10 ^ 7`. -/
def H1 : Prop :=
  ∀ n : ℕ, n > 0 → n ≠ 1 → n ≠ 6 → n ≠ 16 → n ≠ 24 → n ≤ 10000000 → 0 < OeisA219791.a n

/-- The open tail past the verified range. -/
def H2 : Prop :=
  ∀ n : ℕ, n > 0 → n ≠ 1 → n ≠ 6 → n ≠ 16 → n ≠ 24 → 10000000 < n → 0 < OeisA219791.a n

theorem main : H1 → H2 → type_of% @OeisA219791.conjecture_1 := by
  intro h1 h2 n hn h1' h6 h16 h24
  by_cases h : n ≤ 10000000
  · exact h1 n hn h1' h6 h16 h24 h
  · exact h2 n hn h1' h6 h16 h24 (by omega)

end OMA.R_OeisA219791_conjecture_1_R1
