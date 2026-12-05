import Mathlib

/-!
# OEIS A369040: restricted growth transform of the pair (A003415, A342014)

Source: https://oeis.org/A369040
Credit: Sudharsan Rajendiran

A369040 is the lexicographically earliest infinite sequence such that `a(i) = a(j)` implies
`A003415(i) = A003415(j)` and `A342014(i) = A342014(j)`, for all `i, j >= 1`, where A003415 is the
arithmetic derivative and A342014(n) = A003415(n) mod n. A369050 is the lexicographically earliest infinite sequence such
that `A369050(i) = A369050(j)` implies `f(i) = f(j)`, where `f(1) = 1` and, for `n > 1`, `f(n)` is
the pair `[A003415(n), A369049(n)]` with `A369049(n) = n mod n'`. The entry A369040 records the
conjecture (Antti Karttunen) `A369050(i) = A369050(j) => a(i) = a(j)`.

Conventions: for such lexicographically earliest (restricted growth) sequences, `a(i) = a(j)`
holds exactly when the underlying values agree, so the conjecture is equivalent to: for all
`i, j >= 1`, if `f(i) = f(j)` then `A003415(i) = A003415(j)` and `A342014(i) = A342014(j)`. We state it in
this form, encoding `f` as an `Option` (`none` at `n = 1`, `some (n', n mod n')` for `n > 1`). The
arithmetic derivative is `n' = Sum_{p | n} v_p(n) * (n / p)` (so `1' = 0` and `p' = 1` for primes `p`).
-/

namespace OMA.S_oeis_a369040

/-- A003415(n): the arithmetic derivative of `n`. -/
def deriv (n : ℕ) : ℕ :=
  ∑ p ∈ n.primeFactors, n.factorization p * (n / p)

/-- A342014(n): the arithmetic derivative of `n` taken modulo `n`. -/
def g (n : ℕ) : ℕ :=
  deriv n % n

/-- The function underlying A369050: `none` at `n = 1`, otherwise the pair `(n', n mod n')`. -/
def f (n : ℕ) : Option (ℕ × ℕ) :=
  if n = 1 then none else some (deriv n, n % deriv n)

theorem main : ∀ i j : ℕ, 1 ≤ i → 1 ≤ j → f i = f j →
    deriv i = deriv j ∧ g i = g j := by
  sorry

end OMA.S_oeis_a369040
