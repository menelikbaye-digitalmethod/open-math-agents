import Mathlib

/-!
Source: https://mathoverflow.net/questions/430216
Credit: @joaonevess

> Then he said that $\|V''\|=\|R(V,U)U\|\leq kr^2$, but I think that we
> can only get $g(R(V,U)U,V)\leq kr^2$. So how did he arrived at this
> conclusion?

This is the requested pointwise estimate in the proof of Lemma 4.3 of
J.-H. Eschenburg, Local convexity and nonnegative curvature,
https://opus.bibliothek.uni-augsburg.de/opus4/frontdoor/index/index/year/2019/docId/57849.
As in the paper, U is the derivative in the radial parameter s and V
the derivative in t. Parallel transport and constant geodesic speed
give the bound on U, and the question supplies the bound on V from
Rauch comparison. The statement uses the strict bounds from the post.
The ambient inner product space is the tangent space at the point of
evaluation. The trilinear tensor carries the Riemann curvature
symmetries. The sectional bound is written without division, with
the squared area of the plane generators as denominator before clearing.
The second covariant derivative is denoted Vpp and satisfies the Jacobi
equation at that point. These are the data used in the asked deduction
from sectional curvature to the norm estimate.

The sole answer identifies polarization and chooses the unit direction
of R(V,U)U. The proof uses plus-minus polarization in those directions
to obtain the constant k times r squared. No numerical source data are
given.
-/

namespace OMA.S_mo_430216

open scoped InnerProductSpace

universe u

abbrev CurvatureTensor (E : Type u) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :=
  E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] E

def CurvatureSymmetries {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (R : CurvatureTensor E) : Prop :=
  (∀ x y z, R x y z = -R y x z) ∧
  (∀ x y z w, ⟪R x y z, w⟫_ℝ = -⟪R x y w, z⟫_ℝ) ∧
  (∀ x y z w, ⟪R x y z, w⟫_ℝ = ⟪R z w x, y⟫_ℝ) ∧
  (∀ x y z, R x y z + R y z x + R z x y = 0)

def SectionalBounds {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (R : CurvatureTensor E) (k : ℝ) : Prop :=
  ∀ x y, 0 ≤ ⟪R x y y, x⟫_ℝ ∧
    ⟪R x y y, x⟫_ℝ ≤ k * (‖x‖^2 * ‖y‖^2 - ⟪x, y⟫_ℝ^2)

theorem main :
    ∀ (E : Type u) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [FiniteDimensional ℝ E] (R : CurvatureTensor E) (k r : ℝ),
      CurvatureSymmetries R → 0 ≤ k → SectionalBounds R k →
      ∀ U V Vpp : E, ‖U‖ < r → ‖V‖ < 1 → Vpp = -R V U U →
        ‖Vpp‖ = ‖R V U U‖ ∧ ‖R V U U‖ ≤ k * r^2 := by
  sorry

end OMA.S_mo_430216
