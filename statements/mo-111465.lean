import Mathlib
/-!
# finite etale group scheme over a field
Source: https://mathoverflow.net/questions/111465
Credit: @Aryan-Poonacha
Could I have an example of a finite etale group scheme over a field k which is not a constant group scheme?
There was no accepted answer on 2026-11-29 UTC. Chandan Singh Dalawat suggested
the roots-of-unity example in a comment on 2012-11-04. Only the Lean formalization is our own.
A finite group scheme over a field is affine, so we specify its coordinate Hopf algebra.
A finite étale group scheme is constant exactly when its coordinate algebra splits as a product of copies of the field.
This also exhibits a nonrational point as requested in the follow-up.
-/
namespace OMA.S_mo_111465

theorem main :
    ∃ (k : Type) (hk : Field k),
      letI : Field k := hk
      ∃ (A : Type) (hA : CommRing A),
        letI : CommRing A := hA
        ∃ hH : HopfAlgebra k A,
          letI : HopfAlgebra k A := hH
          Module.Finite k A ∧ Algebra.Etale k A ∧
            ∀ n : ℕ, ¬ Nonempty (A ≃ₐ[k] (Fin n → k)) := by
  sorry

end OMA.S_mo_111465
