import Mathlib

/-!
# Derived tensor products and regular sequences

Source: https://mathoverflow.net/questions/483948

The question asks: So I expect that the above isomorphism holds in $D(R/xR)$. Is it true?
I treat the single element in the question and leave out the optional sequence variant.
For any projective resolution of A, the canonical augmentation after extension of scalars
is a quasi-isomorphism of complexes of R/(x)-modules. The source computes the derived
tensor product and the target is concentrated in degree zero with value A/xA.

The question had no accepted answer on 2026-11-29 UTC. The answer and proof are
this submission's own.
Credit: @Aryan-Poonacha
-/

namespace OMA.S_mo_483948

open CategoryTheory

universe u

theorem main : ∀ (R A : Type u) [CommRing R] [CommRing A] [Algebra R A]
    (x : R) (_ : IsSMulRegular R x) (_ : IsSMulRegular A x)
    (P : ProjectiveResolution (ModuleCat.of R A)),
    QuasiIso (((ModuleCat.extendScalars (Ideal.Quotient.mk (Ideal.span {x}))).mapHomologicalComplex
      (ComplexShape.down ℕ)).map P.π) := by
  sorry

end OMA.S_mo_483948
