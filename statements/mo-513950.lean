import Mathlib

/-!
# Does dualizing the base-change isomorphism for Kähler differentials give the differential of the projection map?

Source: https://mathoverflow.net/questions/513950
Credit: @marcusbuffett
-/

namespace OMA.S_mo_513950

open scoped BigOperators

open scoped TensorProduct

/-- The comparison on each affine base-change square. A tangent section
on the pullback scheme is a functional on its relative differentials.
Under the tensor-Hom adjunction, its image under the dual of the
base-change isomorphism is the derivation obtained by restriction along
the first projection. This local identity gives the same map on tangent
sheaves when the original relative differentials are locally free of
finite rank. -/
theorem main :
    ∀ (R S A B : Type) [CommRing R] [CommRing S] [CommRing A] [CommRing B]
      [Algebra R S] [Algebra R A] [Algebra R B] [Algebra S B] [Algebra A B]
      [IsScalarTower R S B] [IsScalarTower R A B] [Algebra.IsPushout R S A B]
      (θ : Ω[B⁄S] →ₗ[B] B),
      (θ.comp (KaehlerDifferential.tensorKaehlerEquiv R S A B).toLinearMap)
          ∘ (fun x : A => (1 : B) ⊗ₜ[A] KaehlerDifferential.D R A x) =
        (KaehlerDifferential.linearMapEquivDerivation S B θ : B → B) ∘ algebraMap A B := by
  sorry

end OMA.S_mo_513950
