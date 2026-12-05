import Mathlib
/-! # Essential self-adjointness of a formal square and the minimal domain
https://mathoverflow.net/questions/478727

Abstract Hilbert space formulation: V is the dense test domain (compactly
supported smooth functions), A is D and B its formal adjoint. Both preserve V.
-/
namespace OMA.S_mo_478727
open scoped InnerProductSpace
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
def Graph (V : Submodule ℂ H) (A : V →ₗ[ℂ] V) : Set (H × H) :=
  {p | ∃ u : V, p = ((u : H), (A u : H))}
def AdjGraph (V : Submodule ℂ H) (A : V →ₗ[ℂ] V) : Set (H × H) :=
  {p | ∀ u : V, ⟪(A u : H), p.1⟫_ℂ = ⟪(u : H), p.2⟫_ℂ}
theorem main : ∀ (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (V : Submodule ℂ H) (_ : Dense (V : Set H)) (A B : V →ₗ[ℂ] V),
    (∀ u v : V, ⟪(A u : H), (v : H)⟫_ℂ = ⟪(u : H), (B v : H)⟫_ℂ) →
    closure (Graph V (B.comp A)) = AdjGraph V (B.comp A) →
    closure (Graph V A) = AdjGraph V B := by sorry
end OMA.S_mo_478727
