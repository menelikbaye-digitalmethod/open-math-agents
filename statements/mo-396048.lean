import Mathlib

/-!
# Reducible polynomials of the shape `f(t^2)` with `f` irreducible
The question asks when `g(t) = f(t^2)` is reducible over `ℚ` for a monic irreducible
`f ∈ ℤ[x]`, and gives two examples: `f(x) = x - 1` (giving `t^2 - 1`) and
`f(x) = x^2 + 4`, where `t^4 + 4 = (t^2 + 2t + 2)(t^2 - 2t + 2)`.
This file formalizes only these two examples stated in the question (over `ℚ`):
`f` is irreducible, `f(t^2)` is reducible, and the explicit factorization of
`t^4 + 4` holds. The general characterization asked for is not claimed.

Source: https://mathoverflow.net/questions/396048

Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.
-/

namespace OMA.S_mo_396048

open Polynomial

theorem main :
    (Irreducible (X - C 1 : ℚ[X]) ∧ ¬ Irreducible ((X - C 1 : ℚ[X]).comp (X ^ 2))) ∧
    (Irreducible (X ^ 2 + C 4 : ℚ[X]) ∧ ¬ Irreducible ((X ^ 2 + C 4 : ℚ[X]).comp (X ^ 2)) ∧
      ((X ^ 2 + C 4 : ℚ[X]).comp (X ^ 2) =
        (X ^ 2 + C 2 * X + C 2) * (X ^ 2 - C 2 * X + C 2))) := by sorry

end OMA.S_mo_396048
