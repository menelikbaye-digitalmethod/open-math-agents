import Mathlib

/-! Source: https://mathoverflow.net/questions/21355 -/

namespace OMA.S_mo_21355

open Polynomial

/-- An integer polynomial in x and y belongs to this subring if its
restriction to y = 0 is constant. The outer polynomial variable is y. -/
noncomputable def lineRing : Subring (Polynomial (Polynomial ℤ)) :=
  (C : ℤ →+* Polynomial ℤ).range.comap constantCoeff

/-- Even for the real algebraic set y = 0, the bounded integer polynomial
ring need not be finitely generated. This example describes the entire
ring, including all polynomials that vanish on the line. -/
theorem main :
    (∀ p : Polynomial (Polynomial ℤ), p ∈ lineRing ↔
      ∃ M : ℝ, ∀ x : ℝ, |((p.coeff 0).map (Int.castRingHom ℝ)).eval x| ≤ M) ∧
    ¬ ∃ t : Finset (Polynomial (Polynomial ℤ)),
      Subring.closure (t : Set (Polynomial (Polynomial ℤ))) = lineRing := by sorry

end OMA.S_mo_21355
