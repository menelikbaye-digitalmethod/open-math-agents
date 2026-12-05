import Mathlib

/-!
# The geometric mean of two positive definite matrices solves the Riccati equation uniquely

Source: https://mathoverflow.net/questions/312841

The question recalls the geometric mean `A ♮ B = A^{1/2} (A^{-1/2} B A^{-1/2})^{1/2} A^{1/2}` of
two positive definite Hermitian matrices and the well-known fact that it is the unique positive
definite solution `X` of the Riccati equation `X A⁻¹ X = B`, equivalently `X⁻¹ A X⁻¹ B = I`; it
then asks about means of three or more matrices. We state the quoted fact for complex `n × n`
matrices, with `CFC.sqrt` as the positive semidefinite square root: `A ♮ B` is positive definite,
it solves `X A⁻¹ X = B`, every positive definite solution equals it, and for positive definite
`X` the two forms of the equation are equivalent. The questions about three or more matrices are
not stated.
-/

namespace OMA.S_mo_312841

open scoped MatrixOrder ComplexOrder

/-- The geometric mean `A^{1/2} (A^{-1/2} B A^{-1/2})^{1/2} A^{1/2}` of two complex matrices,
where the square root is the positive semidefinite square root `CFC.sqrt`. -/
noncomputable def geomMean {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  CFC.sqrt A * CFC.sqrt ((CFC.sqrt A)⁻¹ * B * (CFC.sqrt A)⁻¹) * CFC.sqrt A

theorem main : ∀ (n : ℕ) (A B : Matrix (Fin n) (Fin n) ℂ), A.PosDef → B.PosDef →
    (geomMean A B).PosDef ∧ geomMean A B * A⁻¹ * geomMean A B = B ∧
    (∀ X : Matrix (Fin n) (Fin n) ℂ, X.PosDef → X * A⁻¹ * X = B → X = geomMean A B) ∧
    (∀ X : Matrix (Fin n) (Fin n) ℂ, X.PosDef → (X * A⁻¹ * X = B ↔ X⁻¹ * A * X⁻¹ * B = 1)) := by
  sorry

end OMA.S_mo_312841
