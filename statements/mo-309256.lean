import Mathlib

namespace OMA.S_mo_309256

/-- MathOverflow 309256. Over an algebraically closed field of characteristic
zero, is a subalgebra over which a polynomial ring is finite and flat itself
a polynomial algebra? -/
theorem main :
    ∀ (k : Type) [Field k] [IsAlgClosed k] [CharZero k] (n : ℕ)
      (A : Subalgebra k (MvPolynomial (Fin n) k)),
      Module.Finite A (MvPolynomial (Fin n) k) →
      Module.Flat A (MvPolynomial (Fin n) k) →
      ∃ m : ℕ, Nonempty (A ≃ₐ[k] MvPolynomial (Fin m) k) := by
  sorry

end OMA.S_mo_309256
