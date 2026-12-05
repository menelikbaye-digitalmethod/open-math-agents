import Mathlib

/-!
Source: https://mathoverflow.net/questions/64976
Credit: @joaonevess

Question: Is it true that all irreducible unitary representations of a
residually finite group are finite dimensional?

Residual finiteness is Mathlib's condition that finite-index normal subgroups
have trivial intersection. A unitary representation is a homomorphism to
the group of complex-linear isometric automorphisms of a complex Hilbert
space. Irreducibility means the Hilbert space is nonzero and the only closed
invariant complex subspaces are zero and the whole space. Dimension is over
the complex numbers.

The posted answer gives a negative answer. The proof supplies an explicit
example, the lamplighter group acting by shifts and sign changes on the
square-summable complex functions on the integers. Reduction modulo a large
integer separates any prescribed nonidentity group element. A single lamp
gives the projection onto its coordinate by subtracting its action from
the identity and dividing by two. Translations then generate all coordinate
vectors from any nonzero invariant closed subspace.
-/

namespace OMA.S_mo_64976

def IsIrreducible {G H : Type} [Group G] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (ρ : G →* (H ≃ₗᵢ[ℂ] H)) : Prop :=
  Nontrivial H ∧ ∀ W : Submodule ℂ H, IsClosed (W : Set H) →
    (∀ (g : G) (x : H), x ∈ W → ρ g x ∈ W) →
    W = ⊥ ∨ W = ⊤

theorem main :
    ∀ (G : Type) [Group G], Group.ResiduallyFinite G →
      ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
        (ρ : G →* (H ≃ₗᵢ[ℂ] H)),
        IsIrreducible ρ → FiniteDimensional ℂ H := by
  sorry

end OMA.S_mo_64976
