import Mathlib

/-! Source: https://mathoverflow.net/questions/361019 -/

namespace OMA.S_mo_361019

abbrev Plane (R : Type*) [CommRing R] := MvPolynomial (Fin 2) R

noncomputable def jacobian {R : Type*} [CommRing R] (P Q : Plane R) : Plane R :=
  MvPolynomial.pderiv 0 P * MvPolynomial.pderiv 1 Q -
    MvPolynomial.pderiv 1 P * MvPolynomial.pderiv 0 Q

/-- Examples over any coefficient ring, including the ring of complex
polynomials in x and every characteristic-zero field. -/
theorem main : ∀ (R : Type) [CommRing R] (a b : R), ∃ P Q : Plane R,
    P = MvPolynomial.X 0 + MvPolynomial.C a * MvPolynomial.X 1 ^ 2 ∧
    Q = MvPolynomial.X 1 + MvPolynomial.C b * P ^ 2 ∧
    jacobian P Q = MvPolynomial.C 1 := by sorry

end OMA.S_mo_361019
