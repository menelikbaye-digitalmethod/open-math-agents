import Mathlib

namespace OMA.S_mo_314411

/-- The scalar unitary viewed as a unitary in a complex star algebra. -/
def scalarUnitary (A : Type*) [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A] :
    unitary ℂ →⋆* unitary A := Unitary.map (StarMonoidHom.ofClass (StarAlgHom.ofId ℂ A))

/-- The Anzai skew shift lifts to a star automorphism of the rotation C*-algebra.
The rotation algebra is specified by its universal property (only the endomorphism
instance is needed). Source: https://mathoverflow.net/questions/314411 -/
theorem main : ∀ (A : Type*) [CStarAlgebra A],
    ∀ (q a : unitary ℂ) (U V : unitary A),
    U * V = scalarUnitary A q * (V * U) →
    (∀ X Y : unitary A, X * Y = scalarUnitary A q * (Y * X) →
      ∃! f : A →⋆ₐ[ℂ] A, f (U : A) = (X : A) ∧ f (V : A) = (Y : A)) →
    ∃ e : A ≃⋆ₐ[ℂ] A, e (U : A) = algebraMap ℂ A (a : ℂ) * (U : A) ∧
      e (V : A) = (U : A) * (V : A) := by
  sorry

end OMA.S_mo_314411
