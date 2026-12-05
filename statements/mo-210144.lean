import Mathlib

/-!
# Primes one larger than divisors of lcm(1, ..., L): the example L = 4

For `L` let `C = lcm(1, 2, ..., L)`; the question asks to estimate the number of primes of the form
`q = 1 + d` with `d ∣ C`. It gives the worked example `L = 4`: `C = 12`, the divisors are
`1, 2, 3, 4, 6, 12`, "thence primes `2, 3, 5, 7, 13`".

This file formalizes exactly that worked example: for `L = 4` the set of primes `q` of the form
`1 + d` with `d` dividing `lcm(1, 2, 3, 4)` is `{2, 3, 5, 7, 13}`. The question's actual ask (an
estimate for the count for general `L`, and the table for `L ≤ 61`) is not formalized.

Source: https://mathoverflow.net/questions/210144
Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.
-/

namespace OMA.S_mo_210144

theorem main : {q : ℕ | q.Prime ∧ ∃ d : ℕ, d ∣ (Finset.Icc 1 4).lcm id ∧ q = 1 + d} =
    ({2, 3, 5, 7, 13} : Finset ℕ) := by
  sorry

end OMA.S_mo_210144
