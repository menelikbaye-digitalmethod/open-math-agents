import Mathlib

/-!
# Sum of roots of unity
The question asks for an explicit expression for the quadratic Gauss-type sum
`∑_{k=0}^{n-1} ε^(2k²)` where `ε` is a primitive `n`-th root of unity. This file formalizes
only the special cases `n = 3, 5, 7` (an odd `n`, the sum is a square root of `±n`):
for every complex primitive `n`-th root of unity `ε`, the square of the sum equals
`-3`, `5`, `-7` respectively. It does not give the general closed form, nor the sign of
the square root, nor other `n`.

Source: https://mathoverflow.net/questions/448610

Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.
-/

namespace OMA.S_mo_448610

theorem main :
    (∀ ε : ℂ, IsPrimitiveRoot ε 3 → (∑ k ∈ Finset.range 3, ε ^ (2 * k ^ 2)) ^ 2 = -3) ∧
    (∀ ε : ℂ, IsPrimitiveRoot ε 5 → (∑ k ∈ Finset.range 5, ε ^ (2 * k ^ 2)) ^ 2 = 5) ∧
    (∀ ε : ℂ, IsPrimitiveRoot ε 7 → (∑ k ∈ Finset.range 7, ε ^ (2 * k ^ 2)) ^ 2 = -7) := by sorry

end OMA.S_mo_448610
