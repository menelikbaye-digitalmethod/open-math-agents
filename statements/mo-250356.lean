import Mathlib.Analysis.Matrix.Order

open scoped Matrix MatrixOrder Matrix.Norms.L2Operator ComplexOrder

namespace OMA.S_mo_250356

abbrev Qubit := Matrix (Fin 2) (Fin 2) ℂ

/-- Positivity of the two-by-two amplification, componentwise in the product. -/
def TwoPositive (f : Qubit →ₗ[ℂ] Qubit × Qubit) : Prop :=
  ∀ a b c d : Qubit, (Matrix.fromBlocks a b c d).PosSemidef →
    (Matrix.fromBlocks (f a).1 (f b).1 (f c).1 (f d).1).PosSemidef ∧
    (Matrix.fromBlocks (f a).2 (f b).2 (f c).2 (f d).2).PosSemidef

/-- The proposed converse to the generalized Cauchy–Schwarz inequality,
for a concrete pair of finite-dimensional C*-algebras. -/
theorem main :
    ∀ f : Qubit →ₗ[ℂ] Qubit × Qubit,
      (∀ a, 0 ≤ a → 0 ≤ f a) →
      (∀ a b, f (star b * a) * f (star a * b) ≤ ‖f (star a * a)‖ • f (star b * b)) →
      TwoPositive f := by
  sorry

end OMA.S_mo_250356
