import Mathlib

namespace OMA.S_mo_64939

/-- Integral conjugacy classes represented by a matrix of exact order `p`. -/
def MatrixClasses (p : ℕ) :=
  {c : ConjClasses (Matrix.GeneralLinearGroup (Fin (p - 1)) ℤ) //
    ∃ A, orderOf A = p ∧ ConjClasses.mk A = c}

/-- The classes are finite and their number is the cyclotomic class number. -/
theorem main : ∀ (p : ℕ) [Fact p.Prime],
    Finite (MatrixClasses p) ∧
      Nat.card (MatrixClasses p) = NumberField.classNumber (CyclotomicField p ℚ) := by
  sorry

end OMA.S_mo_64939
