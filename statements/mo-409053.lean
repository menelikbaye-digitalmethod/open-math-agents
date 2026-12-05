import Mathlib

/-!
# Determinant of the conic matrix

Source: https://mathoverflow.net/questions/409053

Formalization: AI-generated with Codex (model GPT-6), submitted by @Genbox.

This expands the determinant used to define P in the question, over any
field of characteristic zero. It does not decide the existence of rational
points on the surface.
-/
namespace OMA.S_mo_409053

theorem main : ∀ {K : Type*} [Field K] [CharZero K] (a0 a1 a2 a3 a4 a5 : K),
    4 * Matrix.det !![a0, a1/2, a2/2; a1/2, a3, a4/2; a2/2, a4/2, a5] =
      4*a0*a3*a5 + a1*a2*a4 - a0*a4^2 - a3*a2^2 - a5*a1^2 := by
  sorry
end OMA.S_mo_409053
