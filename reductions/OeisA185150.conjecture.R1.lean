import FormalConjectures.OEIS.«185150»

-- Reduction OeisA185150.conjecture.R1 of Number of odd primes between n^2 and (n+1)^2 with (n/p) = 1
-- Credit: @johnbeard
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Where Sun's quadratic-character prime count stops being computed

`OeisA185150.a n` counts the odd primes `p` in the interval `(n ^ 2, (n + 1) ^ 2)`
whose Legendre symbol `(n / p)` equals `1`, and the conjecture is that this count
is positive for every `n > 0`. It is a refinement of Legendre's conjecture: a
positive count puts a prime in the interval, but it asks in addition for a prime
of prescribed quadratic character.

The OEIS entry A185150 records how far this has been checked: the entry carries a
`b`-file of the values for `1 <= n <= 10000`, and a comment of Zhi-Wei Sun states
that the conjecture is verified for `n` up to `10 ^ 9`. Nothing is recorded past
that point.

The split below cuts the statement where the published computation stops:

* `H1` is the published range, `a n > 0` for `1 <= n <= 10 ^ 9`. Discharging it is
  a finite computation over the primes below `(10 ^ 9 + 1) ^ 2`, not an argument.
* `H2` is the open tail, `a n > 0` for `n > 10 ^ 9`. This carries the mathematical
  content: it says every interval `(n ^ 2, (n + 1) ^ 2)` far out contains a prime
  with a prescribed quadratic character, which is not known even for the weaker
  question of containing one prime.

Neither hypothesis mentions the other, the target, or `main`; `main` is the case
split at `10 ^ 9`.
-/

namespace OMA.R_OeisA185150_conjecture_R1

/-- The published range: the entry states that the conjecture is verified for `n`
up to `10 ^ 9`. -/
def H1 : Prop :=
  ∀ n : ℕ, 0 < n → n ≤ 10 ^ 9 → 0 < OeisA185150.a n

/-- The open tail: nothing is recorded past the published range. -/
def H2 : Prop :=
  ∀ n : ℕ, 10 ^ 9 < n → 0 < OeisA185150.a n

theorem main : H1 → H2 → type_of% @OeisA185150.conjecture := by
  intro h1 h2 n hn
  by_cases h : n ≤ 10 ^ 9
  · exact h1 n hn h
  · exact h2 n (by omega)

end OMA.R_OeisA185150_conjecture_R1
