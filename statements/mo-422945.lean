import Mathlib

/-!
# Determinant of the identity plus a trace-zero rational matrix

Source: https://mathoverflow.net/questions/422945
Credit: @marcusbuffett

The question asks for conditions that imply the determinant bound and
characterize equality. Its proposed spectral condition is expressed on the
real characteristic polynomial of A + I. This polynomial splits with
nonnegative roots exactly when A has real eigenvalues at least minus one.
-/

namespace OMA.S_mo_422945

noncomputable def shifted {n : ℕ} (A : Matrix (Fin n) (Fin n) ℚ) : Matrix (Fin n) (Fin n) ℝ :=
  (A + 1).map (algebraMap ℚ ℝ)

theorem main : ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℚ),
    A.trace = 0 → (shifted A).charpoly.Splits →
    (∀ x ∈ (shifted A).charpoly.roots, 0 ≤ x) →
    (A + 1).det ≤ 1 ∧ ((A + 1).det = 1 ↔ IsNilpotent A) := by sorry

end OMA.S_mo_422945
