import Mathlib

/-! # Trying to understand morphisms in category of ternary C*-rings
https://mathoverflow.net/questions/406022

A sufficient condition: the source is a unital C*-algebra with its standard
ternary product, and the target is B(H,K) with an isometry H → K.
-/
namespace OMA.S_mo_406022
open ContinuousLinearMap

theorem main : ∀ (A : Type*) [CStarAlgebra A] [Nontrivial A]
    (H K : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (v : H →ₗᵢ[ℂ] K) (φ : A →ₗ[ℂ] (H →L[ℂ] H))
    (hm : ∀ a b, φ (a*b) = φ a * φ b) (hs : ∀ a, φ (star a) = star (φ a)),
    ∃ π : A →ₗ[ℂ] (H →L[ℂ] K),
      (∀ a b c, π (a * star b * c) = (π a).comp ((adjoint (π b)).comp (π c))) ∧
      ∀ b c, φ (star b * c) = (adjoint (π b)).comp (π c) := by sorry
end OMA.S_mo_406022
