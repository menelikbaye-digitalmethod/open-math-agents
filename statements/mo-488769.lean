import Mathlib

/-! # Category of loops
Source: https://mathoverflow.net/questions/488769 -/
open CategoryTheory CategoryTheory.Limits
universe u v
namespace OMA.S_mo_488769
inductive Op where
  | mul | ldiv | rdiv
/-- Equational presentation of loops, with left and right division. -/
structure Loop where
  carrier : Type u
  unit : carrier
  op : Op → carrier → carrier → carrier
  one_mul : ∀ x, op .mul unit x = x
  mul_one : ∀ x, op .mul x unit = x
  mul_ldiv : ∀ x y, op .mul x (op .ldiv x y) = y
  ldiv_mul : ∀ x y, op .ldiv x (op .mul x y) = y
  rdiv_mul : ∀ x y, op .mul (op .rdiv x y) y = x
  mul_rdiv : ∀ x y, op .rdiv (op .mul x y) y = x
/-- Loop homomorphisms preserve the unit and the three operations. -/
structure Hom (A B : Loop.{u}) where
  toFun : A.carrier → B.carrier
  map_unit : toFun A.unit = B.unit
  map_op : ∀ o x y, toFun (A.op o x y) = B.op o (toFun x) (toFun y)
instance : Category Loop.{u} where
  Hom := Hom
  id A := ⟨id, rfl, fun _ _ _ => rfl⟩
  comp f g := ⟨g.toFun ∘ f.toFun, by simp [f.map_unit, g.map_unit],
    fun o x y => by simp [f.map_op, g.map_op]⟩
  id_comp _ := by rfl
  comp_id _ := by rfl
  assoc _ _ _ := by rfl
/-- All small limits and colimits exist in the category of loops. -/
theorem main : HasLimitsOfSize.{v,u} Loop.{u} ∧ HasColimitsOfSize.{v,u} Loop.{u} := by sorry
end OMA.S_mo_488769
