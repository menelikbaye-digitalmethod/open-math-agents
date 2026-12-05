import Mathlib

/-!
# Products of mutually different odd primes that are not of the form `n + φ(n)`

The question asks for the smallest `r` such that `n + φ(n) = q_1 ⋯ q_r` is solvable for every choice of
`r` mutually different odd primes `q_i`. It reports computations of Peter: the smallest products
of `r` mutually different odd primes for which no `n` exists are, for `r = 1, ..., 4`,
`7, 35, 195, 1155` (and `15015, 255255, 4849845, 140645505` for `r = 5, ..., 8`).

This formalizes the reported values for `r = 1, 2, 3`: a number `N` is a product of `r` mutually
different odd primes iff it is odd, squarefree and has exactly `r` prime factors; the claim is that the
least such `N` for which no natural `n` satisfies `n + φ(n) = N` is `7`, `35`, `195`
respectively (`φ` is Euler's totient `Nat.totient`). The cases `r = 4, ..., 8` and the
existence question itself are NOT formalized.

Source: https://mathoverflow.net/questions/357473

Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.
-/

namespace OMA.S_mo_357473

/-- `N` is a product of `r` mutually different odd primes. -/
def OddSqfreeProd (r N : ℕ) : Prop :=
  Odd N ∧ Squarefree N ∧ N.primeFactors.card = r

theorem main :
    IsLeast {N | OddSqfreeProd 1 N ∧ ∀ n : ℕ, n + Nat.totient n ≠ N} 7 ∧
    IsLeast {N | OddSqfreeProd 2 N ∧ ∀ n : ℕ, n + Nat.totient n ≠ N} 35 ∧
    IsLeast {N | OddSqfreeProd 3 N ∧ ∀ n : ℕ, n + Nat.totient n ≠ N} 195 := by sorry

end OMA.S_mo_357473
