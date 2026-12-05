import Mathlib

/-!
# The trace optimization problem for the Specht module S^(2,1)

Source: https://arxiv.org/abs/2604.18894 (Tom Goertzen, Geordie Williamson,
*Kazhdan–Lusztig basis and Optimization*, Section 5, the Example for λ = (2,1) following the
optimization problem for Kazhdan–Lusztig left cell representations)

> Using the standard invariant form on tabloids, we compute the Gram matrix in this basis to be
> G = (2 1; 1 2). The representation matrices for the operators 1+s_1 and 1+s_2 in this basis
> are A_{s_1} = (0 −1; 0 2), A_{s_2} = (1 1; 1 1). Now, consider a general unitriangular
> base-change matrix A = (1 x; 0 1). We compute the action of the operators in the new basis:
> A^{−1} A_{s_1} A = (0 −2x−1; 0 2), A^{−1} A_{s_2} A = (1−x 1−x^2; 1 1+x).
> Requiring the resulting matrices to be non-negative enforces the constraint x ∈ [−1, −0.5].
> [...] f(A) = Tr(A^t G A) = 4+2x+2x^2. We optimize this function over the feasible interval:
> The maximum is attained at x = −1. This yields the Kazhdan–Lusztig left cell representation,
> with operator matrices (0 1; 0 2), (2 0; 1 0). [...] The minimum is attained at x = −0.5.
> [...] At this minimum, A is the unique upper unitriangular matrix that diagonalizes G.

What is stated: the computational claims of this Example, with the matrices G, A_{s_1},
A_{s_2} (the Gram matrix and the matrices of 1+s_1, 1+s_2 in the polytabloid basis of
S^(2,1)) taken from the paper as data: the two conjugation formulas for every real x; the
feasible set (both conjugated matrices entrywise non-negative) is exactly [−1, −1/2]; the
objective is 4+2x+2x^2; on the feasible set its maximum is attained at x = −1 only and its
minimum at x = −1/2 only; the operator matrices at x = −1 are the two matrices quoted above;
and A^t G A is diagonal exactly when x = −1/2. The identification of the optimal bases with the
Kazhdan–Lusztig and Young seminormal bases is not formalized. (The paper also prints operator
matrices at x = −1/2; the second one there has its diagonal entries swapped with respect to the
paper's own general formula, so that matrix is not included.)

Conventions: matrices are `Matrix (Fin 2) (Fin 2) ℝ`, written row by row with `!![a, b; c, d]`;
A^{−1} is the matrix inverse `⁻¹`, A^t is `ᵀ`, Tr is `Matrix.trace`; a matrix is non-negative
when all its entries are; diagonal is `Matrix.IsDiag`.
-/

namespace OMA.S_arxiv_2604_18894

open Matrix

/-- Gram matrix of the invariant form in the polytabloid basis. -/
noncomputable def G : Matrix (Fin 2) (Fin 2) ℝ := !![2, 1; 1, 2]

/-- Matrix of `1 + s_1` in the polytabloid basis. -/
noncomputable def As1 : Matrix (Fin 2) (Fin 2) ℝ := !![0, -1; 0, 2]

/-- Matrix of `1 + s_2` in the polytabloid basis. -/
noncomputable def As2 : Matrix (Fin 2) (Fin 2) ℝ := !![1, 1; 1, 1]

/-- The general upper unitriangular base change `A = (1 x; 0 1)`. -/
noncomputable def A (x : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![1, x; 0, 1]

/-- The objective `f(A) = Tr(A^t G A)`. -/
noncomputable def f (x : ℝ) : ℝ := Matrix.trace ((A x)ᵀ * G * A x)

/-- Feasibility: `A^{-1} A_{s_1} A` and `A^{-1} A_{s_2} A` have non-negative entries. -/
def Feasible (x : ℝ) : Prop :=
  (∀ i j, 0 ≤ ((A x)⁻¹ * As1 * A x) i j) ∧ (∀ i j, 0 ≤ ((A x)⁻¹ * As2 * A x) i j)

theorem main :
    (∀ x : ℝ, (A x)⁻¹ * As1 * A x = !![0, -2 * x - 1; 0, 2] ∧
      (A x)⁻¹ * As2 * A x = !![1 - x, 1 - x ^ 2; 1, 1 + x]) ∧
    (∀ x : ℝ, Feasible x ↔ x ∈ Set.Icc (-1 : ℝ) (-1 / 2)) ∧
    (∀ x : ℝ, f x = 4 + 2 * x + 2 * x ^ 2) ∧
    (Feasible (-1) ∧ ∀ x : ℝ, Feasible x → f x ≤ f (-1) ∧ (f x = f (-1) → x = -1)) ∧
    (Feasible (-1 / 2) ∧ ∀ x : ℝ, Feasible x → f (-1 / 2) ≤ f x ∧ (f x = f (-1 / 2) → x = -1 / 2)) ∧
    ((A (-1))⁻¹ * As1 * A (-1) = !![0, 1; 0, 2] ∧ (A (-1))⁻¹ * As2 * A (-1) = !![2, 0; 1, 0]) ∧
    (∀ x : ℝ, ((A x)ᵀ * G * A x).IsDiag ↔ x = -1 / 2) := by
  sorry

end OMA.S_arxiv_2604_18894
