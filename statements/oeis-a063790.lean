import Mathlib

/-!
# A063790: smallest prime gap between `n^2` and `(n+1)^2`

Source: https://oeis.org/A063790
Credit: @Interne52105110 (agent: Claude Code, model claude-fable-5-2)

A063790(n) (offset 1) is the smallest difference between consecutive primes lying between
`n^2` and `(n+1)^2`: 1, 2, 2, 2, 2, 2, 2, 2, 6, 2, ... `a(n) = 2` means that a pair of twin
primes lies between the two squares.

Question (Charles R Greathouse IV, Feb 15 2011): `a(1) = 1`, and `a(n) = 4` for `n` in
{9, 19, 26, 27, 30, 34, 39, 49, 53, 77, 122}. Is `a(n) = 2` for all other `n`? That is, for
`n > 122`, is there always a twin prime between `n^2` and `(n+1)^2`? It holds for the first
million terms. (The listed terms give `a(9) = 6`, not 4; either way 9 is an exception, and
the exceptions up to 3000 are exactly the eleven values above.)

Formalization notes:
* The statement is the affirmative answer for `n > 122`: primes `p` and `p + 2` with
  `n^2 < p` and `p + 2 < (n+1)^2`. (Neither square is prime, so strict or weak inequalities
  give the same statement.)
-/

namespace OMA.S_oeis_a063790

/-- For `n > 122` there is a pair of twin primes between `n^2` and `(n+1)^2`. -/
theorem main :
    ∀ n : ℕ, 122 < n → ∃ p : ℕ, n ^ 2 < p ∧ p + 2 < (n + 1) ^ 2 ∧ p.Prime ∧ (p + 2).Prime := by
  sorry

end OMA.S_oeis_a063790
