import Mathlib.RingTheory.Coalgebra.Basic

/-!
# Do comodules form an exact category?

Source: https://mathoverflow.net/questions/334769

Let `R` be a commutative ring and `C` an `R`-coalgebra. When `C` is not
flat over `R`, it is natural to ask whether declaring all injections as
admissible monomorphisms and all surjections whose kernel is a subcomodule
as admissible epimorphisms equips the category of right `C`-comodules with
the structure of an exact category.

We formalize and disprove this: in any exact category every conflation
`0 → K → X → Y → 0` must have `K → X` as a categorical kernel of `X → Y`,
whereas we exhibit a commutative ring `R`, an `R`-coalgebra `C`, right
`C`-comodules `K, X, Y, T`, and comodule morphisms `i : K → X`, `p : X → Y`,
and `h : T → X` such that `i` is injective, `p` is surjective,
`range i = ker p`, and `p ∘ h = 0`, yet `h` does not factor through `i` via
any `C`-comodule morphism `g : T → K`.
-/

namespace OMA.S_mo_334769

open scoped TensorProduct

structure RightComodule (R C M : Type*)
    [CommRing R] [AddCommGroup C] [Module R C] [Coalgebra R C]
    [AddCommGroup M] [Module R M] where
  coaction : M →ₗ[R] M ⊗[R] C
  coassoc :
    (TensorProduct.assoc R M C C : (M ⊗[R] C) ⊗[R] C →ₗ[R] M ⊗[R] (C ⊗[R] C)) ∘ₗ
      coaction.rTensor C ∘ₗ coaction =
      (Coalgebra.comul (R := R) (A := C)).lTensor M ∘ₗ coaction
  counit :
    (Coalgebra.counit (R := R) (A := C)).lTensor M ∘ₗ coaction =
      (TensorProduct.mk R M R).flip 1

structure ComoduleHom {R C M N : Type*}
    [CommRing R] [AddCommGroup C] [Module R C] [Coalgebra R C]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (mM : RightComodule R C M) (mN : RightComodule R C N) where
  toLinearMap : M →ₗ[R] N
  map_coaction : mN.coaction ∘ₗ toLinearMap = toLinearMap.rTensor C ∘ₗ mM.coaction

theorem main :
    ∃ (R C : Type) (_ : CommRing R) (_ : AddCommGroup C) (_ : Module R C) (_ : Coalgebra R C)
      (K X Y : Type) (_ : AddCommGroup K) (_ : Module R K)
      (_ : AddCommGroup X) (_ : Module R X) (_ : AddCommGroup Y) (_ : Module R Y)
      (mK : RightComodule R C K) (mX : RightComodule R C X) (mY : RightComodule R C Y)
      (i : ComoduleHom mK mX) (p : ComoduleHom mX mY),
      Function.Injective i.toLinearMap ∧
        Function.Surjective p.toLinearMap ∧
        LinearMap.range i.toLinearMap = LinearMap.ker p.toLinearMap ∧
        ∃ (T : Type) (_ : AddCommGroup T) (_ : Module R T)
          (mT : RightComodule R C T) (h : ComoduleHom mT mX),
          p.toLinearMap.comp h.toLinearMap = 0 ∧
            ¬ ∃ g : ComoduleHom mT mK, i.toLinearMap.comp g.toLinearMap = h.toLinearMap := by
  sorry

end OMA.S_mo_334769
