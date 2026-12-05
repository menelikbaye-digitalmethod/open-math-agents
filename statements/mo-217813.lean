import Mathlib

/-!
# First values of OEIS A076689: smallest k with k * (n-th primorial) + 1 prime

The question defines `a(n)` as the smallest positive integer `k` such that `k * n# + 1` is
prime, where `n#` is the product of the first `n` primes, and remarks that the lower bound `1`
is attained exactly at the primorial primes. Writing `p` for the `n`-th prime (so `n#` is
Mathlib's `primorial p`, the product of all primes `≤ p`), this file formalizes only the
finite computation of `a(n)` for `n = 1, ..., 8`, i.e. `p = 2, 3, 5, 7, 11, 13, 17, 19`:
the values are `1, 1, 1, 1, 1, 4, 8, 11`. The question about upper bounds for
`a(n)` is not claimed.

Source: https://mathoverflow.net/questions/217813

Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.
-/

namespace OMA.S_mo_217813

theorem main : let a : ℕ → ℕ := fun p => sInf {k : ℕ | 0 < k ∧ Nat.Prime (k * primorial p + 1)}
    a 2 = 1 ∧ a 3 = 1 ∧ a 5 = 1 ∧ a 7 = 1 ∧ a 11 = 1 ∧ a 13 = 4 ∧ a 17 = 8 ∧
      a 19 = 11 := by sorry

end OMA.S_mo_217813
