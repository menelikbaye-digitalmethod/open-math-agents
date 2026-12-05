import Mathlib

/-! Source: https://mathoverflow.net/questions/470935 -/

namespace OMA.S_mo_470935

open CategoryTheory TrivSqZeroExt

universe u v w

scoped instance rightModule (k : Type u) [Field k] (V : Type v)
    [AddCommGroup V] [Module k V] : Module kᵐᵒᵖ V :=
  Module.compHom V
    { toFun := MulOpposite.unop
      map_one' := rfl
      map_mul' := fun x y => mul_comm y.unop x.unop
      map_zero' := rfl
      map_add' := fun _ _ => rfl }

scoped instance centralScalar (k : Type u) [Field k] (V : Type v)
    [AddCommGroup V] [Module k V] : IsCentralScalar k V :=
  ⟨fun _ _ => rfl⟩

noncomputable def encodedFunctor {k : Type u} [Field k]
    {V : Type v} [AddCommGroup V] [Module k V]
    {W : Type w} [AddCommGroup W] [Module k W] (f : V →ₗ[k] W) :
    SingleObj (TrivSqZeroExt k V) ⥤ SingleObj (TrivSqZeroExt k W) :=
  SingleObj.mapHom _ _ (TrivSqZeroExt.map f).toMonoidHom

def preservesStructure {k : Type u} [Field k]
    {V : Type v} [AddCommGroup V] [Module k V]
    {W : Type w} [AddCommGroup W] [Module k W]
    (F : SingleObj (TrivSqZeroExt k V) ⥤ SingleObj (TrivSqZeroExt k W)) : Prop :=
  let g := (SingleObj.mapHom (TrivSqZeroExt k V) (TrivSqZeroExt k W)).symm F
  (∀ x y, g (x + y) = g x + g y) ∧
  (∀ r : k, g (algebraMap k (TrivSqZeroExt k V) r) = algebraMap k (TrivSqZeroExt k W) r) ∧
  (∀ x, (g x).fst = x.fst)

/-- A vector space can be represented by a one-object linear category with an augmentation, so that augmentation-preserving linear functors are exactly linear maps. -/
theorem main : ∀ (k : Type u) [Field k] (V : Type v) [AddCommGroup V] [Module k V]
    (W : Type w) [AddCommGroup W] [Module k W]
    (F : SingleObj (TrivSqZeroExt k V) ⥤ SingleObj (TrivSqZeroExt k W)),
    preservesStructure F ↔ ∃! f : V →ₗ[k] W, encodedFunctor f = F := by sorry

end OMA.S_mo_470935
