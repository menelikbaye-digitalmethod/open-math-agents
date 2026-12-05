import Mathlib

/-!
# OEIS A369046: restricted growth transform of the pair (A003415, A069359)

Source: https://oeis.org/A369046
Credit: Sudharsan Rajendiran

A369046 is the lexicographically earliest infinite sequence such that `a(i) = a(j)` implies
`A003415(i) = A003415(j)` and `A069359(i) = A069359(j)`, for all `i, j >= 1`, where A003415 is the
arithmetic derivative and A069359(n) = Sum_{p | n} n/p (sum over the distinct primes `p` dividing `n`). A369050 is the lexicographically earliest infinite sequence such
that `A369050(i) = A369050(j)` implies `f(i) = f(j)`, where `f(1) = 1` and, for `n > 1`, `f(n)` is
the pair `[A003415(n), A369049(n)]` with `A369049(n) = n mod n'`. The entry A369046 records the
conjecture (Antti Karttunen) `A369050(i) = A369050(j) => a(i) = a(j)`.

Conventions: for such lexicographically earliest (restricted growth) sequences, `a(i) = a(j)`
holds exactly when the underlying values agree, so the conjecture is equivalent to: for all
`i, j >= 1`, if `f(i) = f(j)` then `A003415(i) = A003415(j)` and `A069359(i) = A069359(j)`. We state it in
this form, encoding `f` as an `Option` (`none` at `n = 1`, `some (n', n mod n')` for `n > 1`). The
arithmetic derivative is `n' = Sum_{p | n} v_p(n) * (n / p)` (so `1' = 0` and `p' = 1` for primes `p`).
-/

namespace OMA.S_oeis_a369046

/-- A003415(n): the arithmetic derivative of `n`. -/
def deriv (n : ℕ) : ℕ :=
  ∑ p ∈ n.primeFactors, n.factorization p * (n / p)

/-- A069359(n): `Sum_{p | n} n / p` over the distinct primes `p` dividing `n`. -/
def g (n : ℕ) : ℕ :=
  ∑ p ∈ n.primeFactors, n / p

/-- The function underlying A369050: `none` at `n = 1`, otherwise the pair `(n', n mod n')`. -/
def f (n : ℕ) : Option (ℕ × ℕ) :=
  if n = 1 then none else some (deriv n, n % deriv n)

theorem main : ∀ i j : ℕ, 1 ≤ i → 1 ≤ j → f i = f j →
    deriv i = deriv j ∧ g i = g j := by
  sorry

end OMA.S_oeis_a369046
