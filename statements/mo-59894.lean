import Mathlib

/-!
# Find the point on the Stiefel Manifold that is closest to a matrix

Source: https://mathoverflow.net/questions/59894
Credit: @xor2k

The question (MathOverflow 59894) reads:
  I'd like to generalize this to X in R^{n x k} where the sphere is replaced with a Stiefel
  manifold Z^T Z = I_{k x k}.
  Originally the columns of X constitute the orthonormal basis of k-dimensional subspace of R^n,
  which means X is on the Stiefel manifold. But the matrix is perturbed by some random matrix E
  such that X~ = X + E. I want to find the closest point of X~ that is on the Stiefel manifold.
  In this case, the distance between two matrices X and Y must be measured by comparing their
  orthonormal projectors ||X X^T - Y Y^T||_2 to avoid technical issues with ordering and
  rotations among the basis vectors.
  I think there exists only one point Y on the Stiefel manifold that is closest to X~, but I'm
  not sure how to find it. One thing I can try is employing Lagrange multipler and try to
  minimize ||X~ X~^T - Y Y^T||_2 subject to Y^T Y = I, but I'm not sure whether I have to compute
  derivative of a spectral norm of a matrix.

What is stated: the belief of the asker that the closest point is unique. `main` says: for all
n, k, every point X of the Stiefel manifold and every perturbation E, any two points Y1, Y2 of the
Stiefel manifold that both minimize the distance ||(X + E)(X + E)^T - Y Y^T||_2 over the Stiefel
manifold have the same orthogonal projector, Y1 Y1^T = Y2 Y2^T. The request for a method to find
the closest point is not a precise claim and is not stated.

Reading choices:
* Uniqueness is read up to the identification made by the asker: Y and Y Q for an orthogonal
  k x k matrix Q have the same projector and hence the same distance, so uniqueness of the matrix
  Y itself fails for a trivial reason (Y and -Y); `main` asks only for uniqueness of Y Y^T, the
  weakest reading.
* ||.||_2 is the spectral norm (the operator norm for the Euclidean norms), as the question says
  (derivative of a spectral norm); in Mathlib this is the scoped instance
  `Matrix.Norms.L2Operator`.
* Random perturbation: the statement quantifies over all perturbations E.
-/

open scoped Matrix.Norms.L2Operator

namespace OMA.S_mo_59894

/-- `Y` lies on the Stiefel manifold: its columns are orthonormal, `Y^T Y = I`. -/
def IsStiefel {n k : ℕ} (Y : Matrix (Fin n) (Fin k) ℝ) : Prop :=
  Y.transpose * Y = 1

/-- The distance of the question, `||A A^T - B B^T||_2` with the spectral norm. -/
noncomputable def projDist {n k : ℕ} (A B : Matrix (Fin n) (Fin k) ℝ) : ℝ :=
  ‖A * A.transpose - B * B.transpose‖

/-- `Y` is a point of the Stiefel manifold closest to `Xt`. -/
def IsClosest {n k : ℕ} (Xt Y : Matrix (Fin n) (Fin k) ℝ) : Prop :=
  IsStiefel Y ∧ ∀ Z : Matrix (Fin n) (Fin k) ℝ, IsStiefel Z → projDist Xt Y ≤ projDist Xt Z

/-- The belief of the asker: the point of the Stiefel manifold closest to `X + E` is unique
(up to its projector). -/
theorem main : ∀ (n k : ℕ) (X E : Matrix (Fin n) (Fin k) ℝ), IsStiefel X →
    ∀ Y₁ Y₂ : Matrix (Fin n) (Fin k) ℝ, IsClosest (X + E) Y₁ → IsClosest (X + E) Y₂ →
      Y₁ * Y₁.transpose = Y₂ * Y₂.transpose := by
  sorry

end OMA.S_mo_59894
