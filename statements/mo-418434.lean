import Mathlib

/-! # Fibrations from parametric monads
Source: https://mathoverflow.net/questions/418434

The claimed Eilenberg–Moore extension requires restriction along each parameter
arrow to preserve monad algebras. Here is that assertion for a single parameter
arrow (equivalently, a family indexed by the walking arrow). Monad structures
are specified by their unit, multiplication, and the three monad laws. No
compatibility of the parameter arrow with those structures is assumed.
-/
namespace OMA.S_mo_418434
open CategoryTheory

def MonadLaws {X : Type} [Category.{0} X] (T : X ⥤ X)
    (η : 𝟭 X ⟶ T) (μ : T ⋙ T ⟶ T) : Prop :=
  (∀ x, T.map (η.app x) ≫ μ.app x = 𝟙 (T.obj x)) ∧
  (∀ x, η.app (T.obj x) ≫ μ.app x = 𝟙 (T.obj x)) ∧
  (∀ x, T.map (μ.app x) ≫ μ.app x = μ.app (T.obj x) ≫ μ.app x)

def AlgebraLaws {X : Type} [Category.{0} X] (T : X ⥤ X)
    (η : 𝟭 X ⟶ T) (μ : T ⋙ T ⟶ T) (x : X) (a : T.obj x ⟶ x) : Prop :=
  η.app x ≫ a = 𝟙 x ∧ T.map a ≫ a = μ.app x ≫ a

theorem main : ∀ (X : Type) [Category.{0} X]
    (S T : X ⥤ X) (ηS : 𝟭 X ⟶ S) (μS : S ⋙ S ⟶ S)
    (ηT : 𝟭 X ⟶ T) (μT : T ⋙ T ⟶ T),
    MonadLaws S ηS μS → MonadLaws T ηT μT →
    ∀ (α : S ⟶ T) (x : X) (a : T.obj x ⟶ x),
    AlgebraLaws T ηT μT x a → AlgebraLaws S ηS μS x (α.app x ≫ a) := by
  sorry
end OMA.S_mo_418434
