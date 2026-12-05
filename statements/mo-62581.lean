import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.RingTheory.Ideal.Quotient.Basic

/-!
# Special linear group of a quotient

Source: https://mathoverflow.net/questions/62581

The question asks for an elementary example of a non-surjective coefficient
reduction map on special linear groups. The proposition asserts the existence
of a commutative ring, a nonzero proper ideal, and a matrix size for which
the canonical quotient map induces a non-surjective map on determinant-one
matrices.
-/

namespace OMA.S_mo_62581

/-- Reduction modulo a nonzero proper ideal can fail to lift a determinant-one matrix. -/
theorem main :
    ∃ (A : Type) (_ : CommRing A) (J : Ideal A) (n : ℕ),
      J ≠ ⊥ ∧ J ≠ ⊤ ∧
        ¬ Function.Surjective
          (Matrix.SpecialLinearGroup.map (n := Fin n) (Ideal.Quotient.mk J)) := by sorry

end OMA.S_mo_62581
