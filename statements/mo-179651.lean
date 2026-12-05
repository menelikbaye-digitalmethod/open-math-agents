import Mathlib

namespace OMA.S_mo_179651

open scoped Matrix MatrixOrder Matrix.Norms.L2Operator BigOperators

/-- The standard simplex in Euclidean coordinates. -/
def InSimplex {n : ℕ} (x : Fin n → ℝ) : Prop :=
  (∀ i, 0 ≤ x i) ∧ (∑ i, x i) = 1

/-- The covariance matrix of a probability vector. -/
noncomputable def covariance {n : ℕ} (x : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.diagonal x - Matrix.vecMulVec x x

noncomputable def sqrtTrace {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  (CFC.sqrt (covariance x)).trace

/-- The proposed Euclidean strong concavity with modulus two. As usual
the interpolation gap for modulus `m` is `m / 2` times the squared
distance multiplied by the two weights. -/
theorem main : ∀ (n : ℕ) (x y : Fin n → ℝ) (t : ℝ),
    InSimplex x → InSimplex y → 0 ≤ t → t ≤ 1 →
    t * sqrtTrace x + (1 - t) * sqrtTrace y +
      t * (1 - t) * (∑ i, (x i - y i) ^ 2) ≤
        sqrtTrace (t • x + (1 - t) • y) := by
  sorry

end OMA.S_mo_179651
