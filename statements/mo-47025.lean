import Mathlib

/-!
# Least square given constraint on subcomponents

Source https://mathoverflow.net/questions/47025

For a block matrix A = [A₁ A₂], find the minimizers of ‖A₁ x + A₂ y − b‖
subject to ‖y‖ = g.

Formalization notes

* Finite-dimensional real inner product spaces model the Euclidean spaces of the two parameter
  blocks and the observations. The two linear maps are the two blocks of A.
* The characterization of the minimizers eliminates the first block by orthogonally projecting
  onto its range. The reduced residual is B y − c, with B and c obtained by projecting A₂ and b
  onto the orthogonal complement of that range. This includes rank-deficient first blocks.
* At positive radius, the reduced problem is solved by a Lagrange multiplier and the positive
  semidefiniteness condition on the shifted quadratic form. At zero radius the second block is
  fixed. Existence is asserted whenever the sphere is nonempty.
-/

open scoped InnerProductSpace

namespace OMA.S_mo_47025

variable {E F G : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G]

/-- Feasibility and global optimality for the original constrained least-squares objective. -/
def IsBestFit (A₁ : E →ₗ[ℝ] G) (A₂ : F →ₗ[ℝ] G) (b : G) (g : ℝ)
    (x : E) (y : F) : Prop :=
  ‖y‖ = g ∧ ∀ (u : E) (v : F), ‖v‖ = g →
    ‖A₁ x + A₂ y - b‖ ≤ ‖A₁ u + A₂ v - b‖

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [FiniteDimensional ℝ G]

theorem main : ∀ (A₁ : E →ₗ[ℝ] G) (A₂ : F →ₗ[ℝ] G) (b : G) (g : ℝ),
    let P := A₁.range.starProjection
    let Q := A₁.rangeᗮ.starProjection
    let B := Q.comp A₂.toContinuousLinearMap
    let c := Q b
    ((∃ y : F, ‖y‖ = g) → ∃ (x : E) (y : F), IsBestFit A₁ A₂ b g x y) ∧
    ∀ (x : E) (y : F), IsBestFit A₁ A₂ b g x y ↔
      ‖y‖ = g ∧ A₁ x = P (b - A₂ y) ∧
        (g = 0 ∨ ∃ μ : ℝ,
          (∀ v : F, ⟪B y - c, B v⟫_ℝ + μ * ⟪y, v⟫_ℝ = 0) ∧
          (∀ v : F, 0 ≤ ‖B v‖ ^ 2 + μ * ‖v‖ ^ 2)) := by
  sorry

end OMA.S_mo_47025
