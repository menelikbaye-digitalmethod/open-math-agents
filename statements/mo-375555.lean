import Mathlib

namespace OMA.S_mo_375555

/-- Why trace is more natural than (preferred to) determinant for smooth map f:M→N?
Source: https://mathoverflow.net/questions/375555

The pointwise comparison in orthonormal coordinates, together with its integral
consequence. The trace density is the squared Hilbert–Schmidt norm. The determinant
density is nonnegative, is the squared Jacobian in equal dimensions, and vanishes
when the target dimension is smaller. Both densities are independent of orthonormal
source coordinates. Thus the determinant integral is meaningful (when integrable)
but detects a different quantity from energy; in particular it vanishes for every
map to a lower-dimensional target. The measure in the last clause can be the
Riemannian volume measure and the matrix field the differential in frames. -/
theorem main :
    (∀ (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℝ),
      Matrix.trace (A.transpose * A) =
        ∑ j : Fin n, ‖(WithLp.toLp 2 (fun i : Fin m => A i j) : EuclideanSpace ℝ (Fin m))‖ ^ 2) ∧
    (∀ (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℝ), 0 ≤ (A.transpose * A).det) ∧
    (∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ), (A.transpose * A).det = A.det ^ 2) ∧
    (∀ (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℝ), m < n → (A.transpose * A).det = 0) ∧
    (∀ (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℝ)
      (Q : Matrix (Fin n) (Fin n) ℝ), Q * Q.transpose = 1 →
      Matrix.trace ((A * Q).transpose * (A * Q)) = Matrix.trace (A.transpose * A) ∧
      ((A * Q).transpose * (A * Q)).det = (A.transpose * A).det) ∧
    (∀ (X : Type) [MeasurableSpace X] (μ : MeasureTheory.Measure X)
      (m n : ℕ) (A : X → Matrix (Fin m) (Fin n) ℝ),
      0 ≤ ∫ x, ((A x).transpose * A x).det ∂μ) ∧
    (∀ (X : Type) [MeasurableSpace X] (μ : MeasureTheory.Measure X)
      (m n : ℕ) (A : X → Matrix (Fin m) (Fin n) ℝ),
      m < n → (∫ x, ((A x).transpose * A x).det ∂μ) = 0) := by sorry

end OMA.S_mo_375555
