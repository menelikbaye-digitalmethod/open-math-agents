import Mathlib

/-!
# Uniqueness of a cyclic and separating vector

Source: https://mathoverflow.net/questions/273758
Credit: @marcusbuffett

For a unital representation of a complex C⋆-algebra on a Hilbert space,
cyclicity means that the orbit of the vector is dense, and separation
means that only the zero algebra element annihilates the vector.
-/

namespace OMA.S_mo_273758

def CyclicSeparating {A H : Type} [CStarAlgebra A] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (π : A →ₐ[ℂ] (H →L[ℂ] H)) (ξ : H) : Prop :=
  Dense (Set.range fun a : A => π a ξ) ∧ ∀ a : A, π a ξ = 0 → a = 0

/-- The only representation with a unique such vector is the
representation of the zero algebra on the zero Hilbert space. -/
theorem main :
    ∀ (A H : Type) [CStarAlgebra A] [NormedAddCommGroup H]
      [InnerProductSpace ℂ H] [CompleteSpace H]
      (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)),
      (∃! ξ : H, CyclicSeparating π.toAlgHom ξ) ↔ Subsingleton A ∧ Subsingleton H := by
  sorry

end OMA.S_mo_273758
