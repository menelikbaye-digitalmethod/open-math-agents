import Mathlib

/-!
# Commuting linear Hom with tensor by a finite free module

Source: https://mathoverflow.net/questions/374419#comment949242_374419
Credit: @harryxo

The question asks why tensoring by the Tate module commutes with Hom in
Greenberg's comparison. In the follow-up, the author asks whether for a ring
extension A → B, finite free B-module F, B-module N and A-module M, the
two modules F ⊗[B] Hom_A(M,N) and Hom_A(M,F ⊗[B] N) are A-linearly
isomorphic.

Formalization notes:
* The rings are commutative, as in the commutative algebra setting of the
  question. An A-algebra structure on B supplies the scalar map. The
  A-module structures on F and N are restrictions of scalars, expressed
  by the two scalar tower instances.
* B acts on Hom_A(M,N) through its action on the values in N.
* The isomorphism is the canonical comparison, specified by its value on
  pure tensors. The source's Tate-module case takes A = B = ℤₚ and uses
  that the Tate module is free of rank two.
-/

namespace OMA.S_mo_374419

open scoped TensorProduct

theorem main : ∀ (A B F M N : Type*) [CommRing A] [CommRing B] [Algebra A B]
    [AddCommGroup F] [Module B F] [Module A F] [IsScalarTower A B F]
    [Module.Free B F] [Module.Finite B F]
    [AddCommGroup M] [Module A M]
    [AddCommGroup N] [Module B N] [Module A N] [IsScalarTower A B N],
    ∃ e : (F ⊗[B] (M →ₗ[A] N)) ≃ₗ[A] (M →ₗ[A] (F ⊗[B] N)),
      ∀ (f : F) (g : M →ₗ[A] N) (m : M), e (f ⊗ₜ[B] g) m = f ⊗ₜ[B] (g m) := by
  sorry

end OMA.S_mo_374419
