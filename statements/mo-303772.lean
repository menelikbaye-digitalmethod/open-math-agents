import Mathlib

/-!
# Finiteness of rational solutions from reductions modulo primes
For any finite list of test primes there is an integral two-equation system
whose reductions are the two coordinate variables themselves. Each reduced
ideal is thus the maximal ideal of the origin, even over the algebraic closure.
The same system over the rationals contains a full affine line of solutions.
The last clause also locates an affine line in the three-equation example from
the question.

Source: https://mathoverflow.net/questions/303772
-/

namespace OMA.S_mo_303772


theorem main : (∀ S : Finset ℕ, (∀ p ∈ S, Nat.Prime p) →
      ∃ m : ℕ, 0 < m ∧
        (∀ p ∈ S, ∀ (i : Fin 2),
          (MvPolynomial.X i * (1 - MvPolynomial.C (m : ZMod p) * MvPolynomial.X 0) :
            MvPolynomial (Fin 2) (ZMod p)) = MvPolynomial.X i) ∧
        (∀ y : ℚ, let x := (m : ℚ)⁻¹
          x * (1 - (m : ℚ) * x) = 0 ∧ y * (1 - (m : ℚ) * x) = 0)) ∧
    (∀ t : ℚ, let x : ℚ := 0; let y := t; let z : ℚ := 0
      5/2*x*z^4 - 6*y*z^4 + 27/4*y^2*z^2 + 9/4*z^4 = 0 ∧
      243/32*x*y*z^2 + 405/32*x^2*y - 243/64*x^2 = 0 ∧
      27/8*y^4*z^4 - 135/8*x*y*z^6 + 9*y^2*z^6 + 9/4*z^8 - 9/4*x^2*y^5 = 0) := by sorry

end OMA.S_mo_303772
