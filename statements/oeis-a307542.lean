import Mathlib

/-!
# OEIS A307542: even k whose least Goldbach prime p satisfies k - p < p^2

Source: https://oeis.org/A307542
Credit: Sudharsan Rajendiran

A307542 lists the even integers `k` such that there exists a prime `p` with
`p = min {q : q prime and k - q prime}` and `k - p < p^2`. Corinna Regina Böger conjectured
(Apr 2019) that `a(81) = 63274` is the last term (there are no more terms below `4*10^18`). We state
this as: `63274` is the greatest element of the set of such `k`.

Conventions: `k - q` is natural subtraction (if `q > k` then `k - q = 0` is not prime, so only
`q <= k` count). The least such `q` is expressed with `IsLeast`. The definition reproduces the 81
listed terms (checked numerically up to `2*10^6`).
-/

namespace OMA.S_oeis_a307542

/-- The primes `q` such that `k - q` is also prime. -/
def goldbachPrimes (k : ℕ) : Set ℕ := {q | q.Prime ∧ (k - q).Prime}

/-- The terms of A307542: even `k` whose least prime `p` with `k - p` prime satisfies `k - p < p^2`. -/
def S : Set ℕ :=
  {k | Even k ∧ ∃ p, IsLeast (goldbachPrimes k) p ∧ k - p < p ^ 2}

theorem main : IsGreatest S 63274 := by
  sorry

end OMA.S_oeis_a307542
