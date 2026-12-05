import Mathlib

/-!
# Closed form of the sum of binomial coefficients C(2z, z - k n), the case n = 1

The question (https://mathoverflow.net/questions/291946) asks for a simpler form of
`∑_{k ≥ 1} C(2z, z - k n)` and, in particular, a closed form when `z` is an integer.
This statement formalizes only the special case `n = 1` with `z` a natural number: the terms with
`k > z` vanish, so the sum is `∑_{k=1}^{z} C(2z, z - k)`, and it equals `(4^z - C(2z, z)) / 2`
(as a rational number). Other values of `n` are not covered.

Source: https://mathoverflow.net/questions/291946

Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.
-/

namespace OMA.S_mo_291946

theorem main : ∀ z : ℕ,
    (∑ k ∈ Finset.Icc 1 z, ((2 * z).choose (z - k) : ℚ)) = (4 ^ z - ((2 * z).choose z : ℚ)) / 2 := by sorry

end OMA.S_mo_291946
