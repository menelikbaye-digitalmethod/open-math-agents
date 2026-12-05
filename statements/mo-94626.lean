import Mathlib

namespace OMA.S_mo_94626

/-- MathOverflow 94626 (https://mathoverflow.net/questions/94626/).
For algebraic complex numbers α whose family remains rationally
linearly independent after adjoining 1, the values exp(iπα) are
algebraically independent over the rationals. -/
theorem main :
    ∀ (n : ℕ) (α : Fin n → ℂ),
      (∀ j, IsAlgebraic ℚ (α j)) →
      LinearIndependent ℚ (Fin.cons (1 : ℂ) α) →
      AlgebraicIndependent ℚ (fun j => Complex.exp (Complex.I * (Real.pi : ℂ) * α j)) := by
  sorry

end OMA.S_mo_94626
