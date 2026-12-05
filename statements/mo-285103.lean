import Mathlib

/-!
# Real solution of a complex equation with complex solution

Source: https://mathoverflow.net/questions/285103
Credit: @pankajarm

What is stated:
We refute the question on the Levi-flat embeddable 3-dimensional CR manifold
`M = {(z, w) ∈ ℂ^2 : Im w = 0} ≅ ℝ × ℝ × ℝ` (with coordinates `(x, y, t)` where `z = x + i y`
and `w = t`), following the setting described in the posted answer. Specifically, there exists
a smooth nonzero complex-valued function `f : ℝ × ℝ × ℝ → ℂ` such that the equation
`∂_z φ = f` admits a smooth complex solution `φ : ℝ × ℝ × ℝ → ℂ`, yet admits no `C^2`
real-valued solution `ψ : ℝ × ℝ × ℝ → ℝ` on any nonempty open subset `U ⊆ ℝ × ℝ × ℝ`.

Reading choices:
- The Levi-flat 3-dimensional CR manifold `M ⊂ ℂ^2` given by `Im w = 0` is parameterized by
  `ℝ × ℝ × ℝ` via `(x, y, t) ↦ (x + i y, t)`, with `μ = dz` and `λ = dt`.
- Along the complex tangent direction `z = x + i y`, the operator `∂_z` is the standard
  Wirtinger derivative `wirtingerDeriv φ p = (1 / 2) * (∂_x φ(p) - i ∂_y φ(p))`, expressed
  via the real Fréchet derivative `fderiv ℝ φ p` evaluated at `(1, 0, 0)` and `(0, 1, 0)`.
- A real-valued solution is required to be `C^2` (`ContDiffOn ℝ 2 ψ U`) on a nonempty open
  set `U`, matching the complex-Hessian symmetry argument in the posted answer.

Asks left out:
- Non-Levi-flat CR manifolds (such as strictly pseudoconvex hypersurfaces) are not separately
  formalized, since the Levi-flat case is already an embeddable 3-dimensional CR structure
  and suffices to answer the universal question in the negative.

How it is settled:
Disproved with `f(x, y, t) = i (x - i y) = y + i x`. Then `φ(x, y, t) = i (x^2 + y^2)` is a
smooth complex solution to `∂_z φ = f`. If `ψ` were a `C^2` real-valued solution on a nonempty
open set `U`, taking real and imaginary parts of `∂_z ψ = f` would give `∂_x ψ = 2 y` and
`∂_y ψ = -2 x` on `U`, contradicting the symmetry of mixed second partial derivatives
`∂_y ∂_x ψ = ∂_x ∂_y ψ` (since `2 ≠ -2`).
-/

namespace OMA.S_mo_285103

/-- The Wirtinger derivative `∂_z φ = (1 / 2) * (∂_x φ - i ∂_y φ)` on the Levi-flat
3-dimensional CR manifold `M = ℂ × ℝ ≅ ℝ × ℝ × ℝ`. -/
noncomputable def wirtingerDeriv (φ : ℝ × ℝ × ℝ → ℂ) (p : ℝ × ℝ × ℝ) : ℂ :=
  (1 / 2 : ℂ) * (fderiv ℝ φ p (1, 0, 0) - Complex.I * fderiv ℝ φ p (0, 1, 0))

theorem main :
    ∃ f : ℝ × ℝ × ℝ → ℂ,
      ContDiff ℝ (⊤ : ℕ∞) f ∧
      f ≠ 0 ∧
      (∃ φ : ℝ × ℝ × ℝ → ℂ, ContDiff ℝ (⊤ : ℕ∞) φ ∧ ∀ p, wirtingerDeriv φ p = f p) ∧
      ∀ (U : Set (ℝ × ℝ × ℝ)), IsOpen U → U.Nonempty →
        ¬ ∃ ψ : ℝ × ℝ × ℝ → ℝ, ContDiffOn ℝ 2 ψ U ∧
          ∀ p ∈ U, wirtingerDeriv (fun q => (ψ q : ℂ)) p = f p := by
  sorry

end OMA.S_mo_285103
