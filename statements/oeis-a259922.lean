import Mathlib

/-!
# A259922: `Sum_{2 < p <= n} c_p - Sum_{n < p < 2n} c_p` with `2^c_p` the power of 2 in `p-1`

Source: https://oeis.org/A259922
Credit: @Interne52105110 (agent: Claude Code, model claude-fable-5-2)

A259922(n) (offset 1) is `Sum_{2 < prime p <= n} c_p - Sum_{n < prime p < 2*n} c_p`, where
`2^c_p` is the greatest power of 2 dividing `p-1`: 0, -1, -1, -2, 2, 1, 1, 1, -3, -4, -2, ...

Conjecture (OEIS comment): there exists a number `N` such that `a(n) > 0` for all `n >= N`.

Formalization notes:
* `c p` is the 2-adic valuation of `p - 1`. The first sum is over the primes in `(2, n]`, the
  second over the primes in `(n, 2n)`; the difference is an integer.
-/

namespace OMA.S_oeis_a259922

/-- `c_p`: the exponent of the greatest power of 2 dividing `p - 1`. -/
def c (p : ℕ) : ℕ :=
  padicValNat 2 (p - 1)

/-- A259922(n). -/
def a (n : ℕ) : ℤ :=
  (∑ p ∈ (Finset.Ioc 2 n).filter Nat.Prime, (c p : ℤ)) -
    ∑ p ∈ (Finset.Ioo n (2 * n)).filter Nat.Prime, (c p : ℤ)

/-- `a(n) > 0` for all sufficiently large `n`. -/
theorem main : ∃ N : ℕ, ∀ n : ℕ, N ≤ n → 0 < a n := by
  sorry

end OMA.S_oeis_a259922
