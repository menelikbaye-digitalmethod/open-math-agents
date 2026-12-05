import Mathlib

/-!
# A presheaf need not embed in an external product

Source: user150128, MathOverflow question 348763 (2019),
https://mathoverflow.net/questions/348763. Martin Brandenburg's comment concerns
nonexistence of a universal property. Here the obstruction is to existence of
any monomorphism, even without a minimality condition. For set-valued presheaves
a monomorphism is equivalently a componentwise injection. The last condition
below is naturality for the external product, whose restrictions act separately.
-/
namespace OMA.S_mo_348763
open CategoryTheory Opposite

def EmbedsExternal {A B : Type} [SmallCategory A] [SmallCategory B]
    (Z : (A × B)ᵒᵖ ⥤ Type) (X : Aᵒᵖ ⥤ Type) (Y : Bᵒᵖ ⥤ Type) : Prop :=
  ∃ e : ∀ (a : A) (b : B), Z.obj (op (a,b)) → X.obj (op a) × Y.obj (op b),
    (∀ a b, Function.Injective (e a b)) ∧
    ∀ {a a' : A} {b b' : B} (f : a ⟶ a') (g : b ⟶ b') (z : Z.obj (op (a',b'))),
      e a b (Z.map (Quiver.Hom.op (show (a,b) ⟶ (a',b') from (f,g))) z) =
        (X.map f.op (e a' b' z).1, Y.map g.op (e a' b' z).2)

theorem main : ∃ (A B : Type) (_ : SmallCategory A) (_ : SmallCategory B)
    (Z : (A × B)ᵒᵖ ⥤ Type), ∀ (X : Aᵒᵖ ⥤ Type) (Y : Bᵒᵖ ⥤ Type), ¬ EmbedsExternal Z X Y := by
  sorry

end OMA.S_mo_348763
