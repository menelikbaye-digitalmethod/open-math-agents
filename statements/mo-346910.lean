import Mathlib

/-! # Quotients of toric varieties
https://mathoverflow.net/questions/346910

A sufficient case: affine n-space with the full symmetric group permuting the coordinates. The affine quotient's coordinate algebra is again a polynomial algebra, hence its spectrum is affine space (toric).
-/
namespace OMA.S_mo_346910

theorem main : ∀ n : ℕ, 2 ≤ n →
    Nonempty (MvPolynomial (Fin n) ℂ ≃ₐ[ℂ] MvPolynomial.symmetricSubalgebra (Fin n) ℂ) := by sorry

end OMA.S_mo_346910
