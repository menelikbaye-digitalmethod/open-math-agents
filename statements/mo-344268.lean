import Mathlib

/-!
# A ratio bound on a triangle in the unit disk

Source: https://mathoverflow.net/questions/344268
Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.

The question states, as the easy known part, that for `z₁ = r₁ e^{i t₁}`, `z₂ = r₂ e^{i t₂}` in the
unit disk with `|t_j| ≤ π/2`, not collinear with `1`, every `z` in the triangle (convex hull) of
`z₁, z₂, 1` satisfies `|1 - z| / (1 - |z|) ≤ max{|1 - z₁|/(1 - |z₁|), |1 - z₂|/(1 - |z₂|)}`.
Only this stated first inequality is formalized; the second inequality (the actual question,
about `|t|/(1 - r)`) is not.

Formalization notes:
* `|t_j| ≤ π/2` is formalized as `0 ≤ Re z_j`; the points are in the open disk `‖z_j‖ < 1`.
* Non-collinearity with `1` is the hypothesis `¬ Collinear ℝ {z₁, z₂, 1}`.
* The vertex `z = 1` of the triangle gives the value `0 / 0 = 0` in Lean's division, which is
  `≤` the right side (always `≥ 0`); every other point of the triangle has `‖z‖ < 1`.
-/

namespace OMA.S_mo_344268

theorem main : ∀ z₁ z₂ z : ℂ, ‖z₁‖ < 1 → ‖z₂‖ < 1 → 0 ≤ z₁.re → 0 ≤ z₂.re →
    ¬ Collinear ℝ ({z₁, z₂, 1} : Set ℂ) → z ∈ convexHull ℝ ({z₁, z₂, 1} : Set ℂ) →
    ‖1 - z‖ / (1 - ‖z‖) ≤ max (‖1 - z₁‖ / (1 - ‖z₁‖)) (‖1 - z₂‖ / (1 - ‖z₂‖)) := by sorry

end OMA.S_mo_344268
