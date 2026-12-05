import Mathlib

/-!
# Positive-degree bimodule Ext from the dual of a nonsemisimple algebra

Source: https://mathoverflow.net/questions/314142
Credit: @romechenko

We write the enveloping algebra as `A ⊗[K] Aᵐᵒᵖ`, with the two factors
interchanged from the source. On the dual the tensor `a ⊗ op b` sends
`f` to the functional `x ↦ f (b * x * a)`.
-/

open scoped TensorProduct
open MulOpposite

namespace OMA.S_mo_314142

variable (K A : Type) [Field K] [Ring A] [Algebra K A]

private def dualLeft : A →ₐ[K] Module.End K (Module.Dual K A) where
  toFun a := (LinearMap.mulRight K a).dualMap
  map_one' := by ext f x; simp
  map_mul' a b := by ext f x; simp [mul_assoc]
  map_zero' := by ext f x; simp
  map_add' a b := by ext f x; simp [mul_add]
  commutes' r := by
    ext f x
    change f (x * algebraMap K A r) = r * f x
    rw [← Algebra.commutes, ← Algebra.smul_def, map_smul, smul_eq_mul]

private def dualRight : Aᵐᵒᵖ →ₐ[K] Module.End K (Module.Dual K A) where
  toFun b := (LinearMap.mulLeft K b.unop).dualMap
  map_one' := by ext f x; simp
  map_mul' a b := by ext f x; simp [mul_assoc]
  map_zero' := by ext f x; simp
  map_add' a b := by ext f x; simp [add_mul]
  commutes' r := by
    ext f x
    change f (algebraMap K A r * x) = r * f x
    rw [← Algebra.smul_def, map_smul, smul_eq_mul]

private def dualAction : (A ⊗[K] Aᵐᵒᵖ) →ₐ[K] Module.End K (Module.Dual K A) :=
  Algebra.TensorProduct.lift (dualLeft K A) (dualRight K A) fun a b => by
    show dualLeft K A a * dualRight K A b = dualRight K A b * dualLeft K A a
    ext f x
    change f (b.unop * (x * a)) = f (b.unop * x * a)
    rw [mul_assoc]

theorem main :
    ∀ (K A : Type) [Field K] [Ring A] [Algebra K A] [FiniteDimensional K A],
      ¬ IsSemisimpleRing A →
      letI : Module (A ⊗[K] Aᵐᵒᵖ) (Module.Dual K A) :=
        Module.compHom _ (dualAction K A).toRingHom
      letI : Module (A ⊗[K] Aᵐᵒᵖ) A := instModuleTensorProductMop K A
      ∃ i : ℕ, 0 < i ∧
        Nontrivial (CategoryTheory.Abelian.Ext
          (ModuleCat.of (A ⊗[K] Aᵐᵒᵖ) (Module.Dual K A))
          (ModuleCat.of (A ⊗[K] Aᵐᵒᵖ) A) i) := by
  sorry

end OMA.S_mo_314142
