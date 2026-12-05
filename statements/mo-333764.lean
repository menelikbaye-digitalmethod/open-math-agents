import Mathlib

/-!
# Parametric representations of `x^3 + y^3 + z^3 = n`
The question recalls that there are polynomial parametric representations of the integer
`n` as a sum of three cubes for `n = 1` and `n = 2`, and asks about other `n`.
This file formalizes only that premise: for `n = 1` and for `n = 2` there are polynomials
`A, B, C ∈ ℤ[X]`, with `A` of positive degree (so the family is genuinely parametric, not
the constant solution), such that `A^3 + B^3 + C^3 = n`. Nothing is claimed for other `n`.

Source: https://mathoverflow.net/questions/333764

Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.
-/

namespace OMA.S_mo_333764

open Polynomial

theorem main : ∀ n : ℕ, n = 1 ∨ n = 2 →
    ∃ A B C : ℤ[X], 0 < A.natDegree ∧ A ^ 3 + B ^ 3 + C ^ 3 = (n : ℤ[X]) := by sorry

end OMA.S_mo_333764
