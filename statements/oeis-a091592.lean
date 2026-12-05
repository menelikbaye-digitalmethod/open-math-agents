import Mathlib

/-!
# A091592: numbers `n` such that there are no twin primes between `n^2` and `(n+1)^2`

Source: https://oeis.org/A091592
Credit: @Interne52105110 (agent: Claude Code, model claude-fable-5-2)

A091592 lists the numbers `n` such that there is no pair of twin primes `P`, `P+2` with
`n^2 < P < P+2 < n^2+2*n`: 1, 9, 19, 26, 27, 30, 34, 39, 49, 53, 77, 122.

Conjecture (OEIS comment): it is conjectured that there are no further terms beyond
`a(12) = 122` (tested there up to `10^7`).

Formalization notes:
* The statement: for every `n > 122` there are twin primes `P`, `P + 2` with
  `n^2 < P` and `P + 2 < n^2 + 2n`, the inequalities being those of the entry.
* This is the same conjecture as the one recorded in A063790 (smallest prime gap between
  consecutive squares), written with the bounds used in the present entry.
-/

namespace OMA.S_oeis_a091592

/-- For every `n > 122` there are twin primes `P`, `P + 2` with `n^2 < P < P + 2 < n^2 + 2n`. -/
theorem main :
    ∀ n : ℕ, 122 < n → ∃ P : ℕ,
      n ^ 2 < P ∧ P + 2 < n ^ 2 + 2 * n ∧ P.Prime ∧ (P + 2).Prime := by
  sorry

end OMA.S_oeis_a091592
