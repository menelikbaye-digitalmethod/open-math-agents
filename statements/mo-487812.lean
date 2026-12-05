import Mathlib

namespace OMA.S_mo_487812

/-- What can I conclude about the ideal that generates this Koszul algebra?
Source: https://mathoverflow.net/questions/487812

The defining ideal is invariant under the tensor extension of the given
representation. We state the stronger result for any group and any quotient
presentation: neither quadratic generation nor Koszulness is required.
The action on the quotient is by algebra automorphisms and restricts on its
generators to the prescribed action on V.
-/
theorem main : ∀ {k V F G : Type*} [Field k] [AddCommGroup V] [Module k V]
    [Ring F] [Algebra k F] [Group G]
    (ρ : Representation k G V) (σ : G →* (F ≃ₐ[k] F))
    (I : TwoSidedIdeal (TensorAlgebra k V)) (q : TensorAlgebra k V →ₐ[k] F),
    Function.Surjective q → I = TwoSidedIdeal.ker q →
    (∀ g v, σ g (q (TensorAlgebra.ι k v)) = q (TensorAlgebra.ι k (ρ g v))) →
    ∀ g x, x ∈ I →
      TensorAlgebra.lift k ((TensorAlgebra.ι k).comp (ρ g)) x ∈ I := by
  sorry

end OMA.S_mo_487812
