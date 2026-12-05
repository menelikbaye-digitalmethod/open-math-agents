import Mathlib

/-!
# Zero section of quasi-coherent bundle
Source: https://mathoverflow.net/questions/343060

The zero section is local on the base: on every affine open Spec R, write
E = M~. Its ring map is the augmentation Sym_R M → R, the unique map killing
the degree-one generators. It retracts the structure map. For every affine
test object Spec A over this open, the zero point under the symmetric algebra
universal property factors through that same section. The formula using the
pullback of the dual instead of the dual of the pullback is false, even for
finite modules over Noetherian rings (where the sheaf dual is Hom_R(M,R)~).
-/
namespace OMA.S_mo_343060

/-- Local algebraic description of the zero section, together with the failure
of the proposed dual-base-change description of its ambient functor. -/
theorem main :
    (∀ (R : Type) [CommRing R] (M : Type) [AddCommGroup M] [Module R M],
      ∃! ε : SymmetricAlgebra R M →ₐ[R] R,
        (∀ m, ε (SymmetricAlgebra.ι R M m) = 0) ∧
        ε.toRingHom.comp (algebraMap R (SymmetricAlgebra R M)) = RingHom.id R ∧
        ∀ (A : Type) [CommRing A] [Algebra R A],
          (Algebra.ofId R A).comp ε = SymmetricAlgebra.lift (0 : M →ₗ[R] A)) ∧
    ¬ (∀ (R : Type) [CommRing R] [IsNoetherianRing R]
      (M : Type) [AddCommGroup M] [Module R M] [Module.Finite R M]
      (A : Type) [CommRing A] [Algebra R A],
      Nonempty ((SymmetricAlgebra R M →ₐ[R] A) ≃
        TensorProduct R A (Module.Dual R M))) := by
  sorry

end OMA.S_mo_343060
