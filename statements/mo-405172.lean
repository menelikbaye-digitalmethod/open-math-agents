import Mathlib
/-! # Tannaka without Yoneda?
https://mathoverflow.net/questions/405172

Uncurried formulation: a generalized module morphism with parameter P is
an A-linear map X ⊗ P ⟶ Y. Naturality against all such maps expresses the
enriched wedge condition without choosing internal hom objects.
-/
namespace OMA.S_mo_405172
open CategoryTheory MonoidalCategory
universe v u
variable {V : Type u} [Category.{v} V] [MonoidalCategory V] (A : V) [MonObj A]
structure Module where
  obj : V
  act : A ⊗ obj ⟶ obj
  unit_act : MonObj.one ▷ obj ≫ act = (λ_ obj).hom
  assoc_act : MonObj.mul ▷ obj ≫ act = (α_ A A obj).hom ≫ A ◁ act ≫ act
variable {A}
def Wedge {T : V} (b : (X : Module A) → (T ⊗ X.obj ⟶ X.obj)) : Prop :=
  ∀ (X Y : Module A) (P : V) (f : X.obj ⊗ P ⟶ Y.obj),
    X.act ▷ P ≫ f = (α_ A X.obj P).hom ≫ A ◁ f ≫ Y.act →
    b X ▷ P ≫ f = (α_ T X.obj P).hom ≫ T ◁ f ≫ b Y

theorem main : Wedge (A := A) (fun X => X.act) ∧
    ∀ (T : V) (b : (X : Module A) → (T ⊗ X.obj ⟶ X.obj)), Wedge b →
      ∃! k : T ⟶ A, ∀ X, k ▷ X.obj ≫ X.act = b X := by sorry
end OMA.S_mo_405172
