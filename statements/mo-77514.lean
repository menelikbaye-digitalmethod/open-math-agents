import Mathlib

/-!
# Eigenvalues 1/(4k+1) of the integral operator of the triangle (0,0), (0,π/2), (π/2,0)

Source: https://mathoverflow.net/questions/77514
Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.

The question considers integral operators `(Tf)(x) = ∫ K(x,y) f(y) dy` whose kernel `K` is the
characteristic function of a polygon, and recalls (Elkies) that for the triangle with vertices
`(0,0)`, `(0,π/2)`, `(π/2,0)` the spectrum is `{1/(4k+1)}`. Only the part "each `1/(4k+1)`, `k ∈ ℤ`,
is an eigenvalue" is formalized (not that there is no other spectrum, and not the general question
about other polygons).

Formalization notes:
* For `x ∈ [0, π/2]` the section of the triangle is `y ∈ [0, π/2 - x]`, so
  `(Tf)(x) = ∫_0^{π/2 - x} f(y) dy` (interval integral).
* "Eigenvalue" means there is a function `f`, nonzero at some point of `[0, π/2]`, with
  `(Tf)(x) = λ f(x)` for all `x ∈ [0, π/2]`, where `λ = 1/(4k+1)`.
* Controls: `k = 0`: `f = cos`, `∫_0^{π/2 - x} cos y dy = sin(π/2 - x) = cos x`.
-/

namespace OMA.S_mo_77514

theorem main : ∀ k : ℤ, ∃ f : ℝ → ℝ, (∃ x ∈ Set.Icc (0 : ℝ) (Real.pi / 2), f x ≠ 0) ∧
    ∀ x ∈ Set.Icc (0 : ℝ) (Real.pi / 2),
      ∫ y in (0 : ℝ)..(Real.pi / 2 - x), f y = (1 / (4 * (k : ℝ) + 1)) * f x := by sorry

end OMA.S_mo_77514
