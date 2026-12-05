import Mathlib

/-!
# Squared-error identity for a block Kaczmarz update

Gang Wu and Qiao Chang, *Semi-randomized block Kaczmarz methods with simple
random sampling for large-scale linear systems*, equation (3.7) in the proof
of Theorem 3.1.
https://arxiv.org/abs/2212.08797

For a consistent block, the update removes the projection of the current
error onto the orthogonal complement of the block kernel. The squared
norm of that projection is exactly the reduction in squared error.
-/

namespace OMA.S_arxiv_2212_08797

open scoped InnerProductSpace

/-- Invert the restriction to the orthogonal complement of the kernel after
projecting the right-hand side onto the range. -/
noncomputable def pseudoinverse {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] (A : E →ₗ[ℝ] F) (b : F) : E :=
  (Function.invFun (fun z : A.kerᗮ => A z) (A.range.starProjection b) : A.kerᗮ)

theorem main : ∀ {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] (A : E →ₗ[ℝ] F) (b : F) (x solution : E),
    A solution = b →
    ‖x + pseudoinverse A (b - A x) - solution‖ ^ 2 =
      ‖x - solution‖ ^ 2 - ‖pseudoinverse A (A (x - solution))‖ ^ 2 := by
  sorry

end OMA.S_arxiv_2212_08797
