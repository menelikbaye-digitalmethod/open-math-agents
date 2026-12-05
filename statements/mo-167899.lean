import Mathlib.Algebra.Category.ModuleCat.InjectiveDimension
import Mathlib.RingTheory.Noetherian.Defs
import Mathlib.RingTheory.TensorProduct.Maps

/-!
# Injective dimension over enveloping algebra

Source: https://mathoverflow.net/questions/167899 (user51133, 22 May 2014).

Let `k` be a field and `A` a commutative Noetherian `k`-algebra. The question asks whether, for
every finitely generated `A`-module `M` of finite injective dimension over `A`, the tensor product
`M ⊗[k] M` has finite injective dimension over the enveloping algebra `A ⊗[k] A`.
-/

namespace OMA.S_mo_167899

open scoped TensorProduct

/-- The canonical `k`-algebra action of `A ⊗[k] A` on `M ⊗[k] M`, sending `a₁ ⊗ₜ a₂` to
`m₁ ⊗ₜ m₂ ↦ (a₁ • m₁) ⊗ₜ (a₂ • m₂)`. -/
noncomputable def envAction (k A M : Type) [Field k] [CommRing A] [Algebra k A]
    [AddCommGroup M] [Module k M] [Module A M] [IsScalarTower k A M] :
    (A ⊗[k] A) →ₐ[k] Module.End k (M ⊗[k] M) :=
  let leftAct : A →ₐ[k] Module.End k (M ⊗[k] M) :=
    { toFun := fun a => LinearMap.rTensor M (Algebra.lsmul k k M a)
      map_one' := by ext m₁ m₂; simp
      map_mul' := fun a₁ a₂ => by ext m₁ m₂; simp
      map_zero' := by ext m₁ m₂; simp
      map_add' := fun a₁ a₂ => by ext m₁ m₂; simp
      commutes' := fun r => by
        ext m₁ m₂
        simp [Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul'] }
  let rightAct : A →ₐ[k] Module.End k (M ⊗[k] M) :=
    { toFun := fun b => LinearMap.lTensor M (Algebra.lsmul k k M b)
      map_one' := by ext m₁ m₂; simp
      map_mul' := fun b₁ b₂ => by ext m₁ m₂; simp
      map_zero' := by ext m₁ m₂; simp
      map_add' := fun b₁ b₂ => by ext m₁ m₂; simp
      commutes' := fun r => by
        ext m₁ m₂
        simp [Algebra.algebraMap_eq_smul_one] }
  Algebra.TensorProduct.lift leftAct rightAct fun a b => by
    ext m₁ m₂
    simp [leftAct, rightAct]

/-- `M ⊗[k] M` equipped with its canonical `(A ⊗[k] A)`-module structure. -/
noncomputable def tensorEnvModule (k A M : Type) [Field k] [CommRing A] [Algebra k A]
    [AddCommGroup M] [Module k M] [Module A M] [IsScalarTower k A M] :
    ModuleCat.{0} (A ⊗[k] A) :=
  letI : Module (A ⊗[k] A) (M ⊗[k] M) :=
    Module.compHom (M ⊗[k] M) (envAction k A M).toRingHom
  ModuleCat.of (A ⊗[k] A) (M ⊗[k] M)

/-- If `k` is a field, `A` is a commutative Noetherian `k`-algebra, and `M` is a finitely generated
`A`-module of finite injective dimension over `A`, does `M ⊗[k] M` necessarily have finite injective
dimension over `A ⊗[k] A`? -/
theorem main :
    ∀ (k : Type) [Field k] (A : Type) [CommRing A] [Algebra k A] [IsNoetherianRing A]
      (M : Type) [AddCommGroup M] [Module k M] [Module A M] [IsScalarTower k A M]
      [Module.Finite A M],
      CategoryTheory.injectiveDimension (ModuleCat.of A M) < ⊤ →
        CategoryTheory.injectiveDimension (tensorEnvModule k A M) < ⊤ := by
  sorry

end OMA.S_mo_167899
