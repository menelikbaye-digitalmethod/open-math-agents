import Mathlib

/-!
# How is the commutator defined on a right Hilbert C-star module?

Source: https://mathoverflow.net/questions/489088
Credit: @marcusbuffett
-/

namespace OMA.S_mo_489088

open scoped ComplexOrder
open CStarModule

/-- Right multiplication commutes with an operator having a densely defined adjoint. A separate left action gives the operator commutator on the common domain of the two compositions. -/
theorem main : ∀ (A E : Type) [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    [SMul A E] [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    [CStarModule A E]
    (P Q : Submodule ℂ E) (_ : Dense (P : Set E)) (_ : Dense (Q : Set E))
    (D : P →ₗ[ℂ] E) (Dadj : Q →ₗ[ℂ] E)
    (_ : ∀ (x : P) (y : Q), inner A (D x) (y : E) = inner A (x : E) (Dadj y))
    (a : A) (_ : ∀ x : P, a • (x : E) ∈ P),
    (∀ (x : P) (h : a • (x : E) ∈ P), D ⟨a • (x : E), h⟩ = a • D x) ∧
    ∀ (L : A →ₙₐ[ℂ] E →L[ℂ] E),
      ∃! C : (P.comap (L a).toLinearMap ⊓ P : Submodule ℂ E) →ₗ[ℂ] E,
        ∀ x, C x = D ⟨L a x.val, x.property.1⟩ - L a (D ⟨x.val, x.property.2⟩) := by sorry

end OMA.S_mo_489088
