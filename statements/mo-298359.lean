import Mathlib

/-!
# Does the set of operator monotone functions become larger if we restrict ourselves to real symmetric matrices?

Source: https://mathoverflow.net/questions/298359 (Atul Singh Arora, 20 April 2018)
Credit: @sobrien032

Question: If we only require the functions $f$ to satisfy the aforesaid contraints for real
symmetric matrices, does the resultant set remain the same or does it enlarge? (obviously since
we have weakened our requirement the set can't shrink). In case of the latter, is there a known
characterisation thereof?

`main` states that the two classes are equal: each real-valued function is operator monotone on
real symmetric matrices if and only if it is operator monotone on complex Hermitian matrices.

Conventions:
* The explicit condition `X, Y ≥ 0` includes singular matrices. The scalar domain is therefore
  the closed half-line `ℝ≥0` and the codomain is `ℝ` without a sign restriction.
* The test ranges over all finite sizes, with row and column index `Fin n`. Size zero is vacuous.
  The scoped `MatrixOrder` uses positive semidefiniteness of the difference for each comparison.
  Thus `0 ≤ Y` and `Y ≤ X` imply `0 ≤ X`, and both matrices are self-adjoint. Over `ℝ` this
  means symmetric, and over `ℂ` it means Hermitian.
* `cfc` applies the scalar function to each eigenvalue in the spectral calculus. Every function
  is continuous on a finite spectrum. `extendScalar` supplies an unused value below zero so
  that the function can be passed to Mathlib's real functional calculus.
* Löwner's integral representation is background. The request for a characterization is
  conditional on a strict enlargement and is discharged by equality of the two classes.
-/

namespace OMA.S_mo_298359

open scoped MatrixOrder NNReal

/-- Extend a scalar function on the closed half-line for use in the real functional calculus. -/
noncomputable def extendScalar (f : ℝ≥0 → ℝ) (t : ℝ) : ℝ :=
  if ht : 0 ≤ t then f ⟨t, ht⟩ else 0

/-- Monotonicity in the Löwner order on positive semidefinite matrices of every finite size. -/
def OperatorMonotone (K : Type) [RCLike K] (f : ℝ≥0 → ℝ) : Prop :=
  ∀ (n : ℕ) (X Y : Matrix (Fin n) (Fin n) K),
    0 ≤ Y → Y ≤ X → cfc (extendScalar f) Y ≤ cfc (extendScalar f) X

/-- Restriction to real symmetric matrices preserves the class of operator monotone functions. -/
theorem main : ∀ f : ℝ≥0 → ℝ, OperatorMonotone ℝ f ↔ OperatorMonotone ℂ f := by
  sorry

end OMA.S_mo_298359
