import Mathlib

/-!
# Stewart's formula in plane geometry

The question quotes Stewart's formula as proved in Guggenheimer's book: if `A`, `B`, `C` are
collinear, then for every point `P` of the plane
`PA^2 * BC + PB^2 * CA + PC^2 * AB + AB * BC * CA = 0`,
where `AB`, `BC`, `CA` are directed (signed) lengths along the line.

Formalized here: only this quoted formula, not the (informal) philosophical question of why it
"solves all computational problems in plane geometry".
The line through the origin `O` of the Euclidean plane with unit direction vector `v` is
parametrized by real numbers; `A = O + a v`, `B = O + b v`, `C = O + c v`, so the directed lengths are
`AB = b - a`, `BC = c - b`, `CA = a - c`, and `PA^2` is the squared Euclidean distance.

Source: https://mathoverflow.net/questions/364034

Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.
-/

namespace OMA.S_mo_364034

theorem main : ∀ (O v P : EuclideanSpace ℝ (Fin 2)) (a b c : ℝ), ‖v‖ = 1 →
    dist P (O + a • v) ^ 2 * (c - b) + dist P (O + b • v) ^ 2 * (a - c) +
      dist P (O + c • v) ^ 2 * (b - a) + (b - a) * (c - b) * (a - c) = 0 := by sorry

end OMA.S_mo_364034
