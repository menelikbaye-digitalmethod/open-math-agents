import Mathlib

/-!
# Power sums divided by n(n+1)(2n+1) are polynomials, for d = 1, 2, 3
The question defines `A_d(n) = (∑_{k=1}^n k^(2d)) / (n(n+1)(2n+1))` and recalls
that for fixed `d` this is a polynomial in `n` of degree `2d - 2`. This file
formalizes only that recalled fact in the explicit cases `d = 1, 2, 3`:
`A_1 = 1/6`, `A_2(n) = (3n^2 + 3n - 1)/30`,
`A_3(n) = (3n^4 + 6n^3 - 3n + 1)/42`, stated as identities of the numerators in `ℚ`.
The boundedness question for real `x` is not formalized.

Source: https://mathoverflow.net/questions/199402

Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.
-/

namespace OMA.S_mo_199402

theorem main : ∀ n : ℕ,
    (∑ k ∈ Finset.Icc 1 n, (k : ℚ) ^ 2 = (n : ℚ) * (n + 1) * (2 * n + 1) * (1 / 6)) ∧
    (∑ k ∈ Finset.Icc 1 n, (k : ℚ) ^ 4 =
      (n : ℚ) * (n + 1) * (2 * n + 1) * ((3 * (n : ℚ) ^ 2 + 3 * n - 1) / 30)) ∧
    (∑ k ∈ Finset.Icc 1 n, (k : ℚ) ^ 6 =
      (n : ℚ) * (n + 1) * (2 * n + 1) *
        ((3 * (n : ℚ) ^ 4 + 6 * (n : ℚ) ^ 3 - 3 * n + 1) / 42)) := by sorry

end OMA.S_mo_199402
