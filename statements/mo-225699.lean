import Mathlib

/-!
# The Diophantine equation x^2 = y^p + 2^r z^p

For an odd prime `p ≥ 7` and `r ≥ 2` the question considers `x^2 = y^p + 2^r z^p` and recalls
two explicit solutions: `(x, y, z) = (3, 1, 1)` for `r = 3` (and `(-3, 1, 1)`), and, when only
`gcd(x, y, z) = 1` is assumed, `(x, y, z) = (3 * 2^(r/2), 2, 1)` for `r = p - 3`.

This file formalizes that these explicit triples are solutions: for every prime `p ≥ 7`
(odd, hence `r = p - 3` is even), `(±3)^2 = 1^p + 2^3 * 1^p` and
`(3 * 2^((p-3)/2))^2 = 2^p + 2^(p-3) * 1^p`, over `ℤ`, with `r ≥ 2` in each case.
The classification claim ("no other solutions") is not formalized.

Source: https://mathoverflow.net/questions/225699

Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.
-/

namespace OMA.S_mo_225699

theorem main : ∀ p : ℕ, Nat.Prime p → 7 ≤ p →
    (2 ≤ 3 ∧ ((3 : ℤ)) ^ 2 = 1 ^ p + 2 ^ 3 * 1 ^ p ∧ ((-3 : ℤ)) ^ 2 = 1 ^ p + 2 ^ 3 * 1 ^ p) ∧
    (2 ≤ p - 3 ∧ (3 * 2 ^ ((p - 3) / 2) : ℤ) ^ 2 = 2 ^ p + 2 ^ (p - 3) * 1 ^ p) := by sorry

end OMA.S_mo_225699
