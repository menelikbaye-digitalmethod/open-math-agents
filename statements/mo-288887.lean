import Mathlib

/-!
# Factorization of Gabriel-Zisman localization

Source: https://mathoverflow.net/questions/288887
Credit: @harryxo

Ben Cooper asks whether adjoining a left inverse to each arrow in a collection and
adjoining a right inverse to each arrow give two commuting constructions whose
composite is Gabriel-Zisman localization.

Formalization notes:
* A collection of arrows is a Mathlib `MorphismProperty`. We use Mathlib's
  localization quiver, with all the original arrows and one reverse generator per
  selected arrow. We impose the original category relations and one inverse law
  per reverse generator. In Lean, `f ≫ g` means first `f`, then `g`.
* A one-sided inverse is chosen as part of the data for a lift. There is no
  uniqueness requirement for one-sided inverses in the target category itself.
* The second stage uses the images of the original selected arrows. The
  resulting categories are compared to Mathlib's Gabriel-Zisman localization by
  category isomorphisms compatible with the functors from the original category.
-/

open CategoryTheory
open CategoryTheory.Localization.Construction (LocQuiver ιPaths ψ₁ ψ₂)

namespace OMA.S_mo_288887

universe u v u' v' uA vA uB vB

variable {C : Type u} [Category.{v} C]

/-- The equation imposed on a reverse arrow, with `true` choosing a left inverse. -/
def Law (left : Bool) {X Y : C} (f : X ⟶ Y) (g : Y ⟶ X) : Prop :=
  if left then f ≫ g = 𝟙 X else g ≫ f = 𝟙 Y

/-- The original category relations and the selected one-sided inverse relation. -/
inductive Relations (W : MorphismProperty C) (left : Bool) : HomRel (Paths (LocQuiver W))
  | id (X : C) : Relations W left (ψ₁ W (𝟙 X)) (𝟙 _)
  | comp {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) :
      Relations W left (ψ₁ W (f ≫ g)) (ψ₁ W f ≫ ψ₁ W g)
  | leftInv {X Y : C} (f : X ⟶ Y) (hf : W f) (h : left = true) :
      Relations W left (ψ₁ W f ≫ ψ₂ W f hf) (𝟙 _)
  | rightInv {X Y : C} (f : X ⟶ Y) (hf : W f) (h : left = false) :
      Relations W left (ψ₂ W f hf ≫ ψ₁ W f) (𝟙 _)

/-- The category obtained by freely adjoining the selected one-sided inverses. -/
abbrev Adjoin (W : MorphismProperty C) (left : Bool) :=
  CategoryTheory.Quotient (Relations W left)

/-- The canonical functor into the category with one-sided inverses. -/
def incl (W : MorphismProperty C) (left : Bool) : C ⥤ Adjoin W left where
  obj X := (Quotient.functor (Relations W left)).obj (ιPaths W X)
  map f := (Quotient.functor (Relations W left)).map (ψ₁ W f)
  map_id X := CategoryTheory.Quotient.sound _ (Relations.id X)
  map_comp f g := CategoryTheory.Quotient.sound _ (Relations.comp f g)

/-- The chosen reverse generator in the quotient. -/
def reverse (W : MorphismProperty C) (left : Bool) {X Y : C} (f : X ⟶ Y)
    (hf : W f) : (incl W left).obj Y ⟶ (incl W left).obj X :=
  (Quotient.functor (Relations W left)).map (ψ₂ W f hf)

/-- A functor extends uniquely when the images of the reverse generators are prescribed. -/
def OneSidedUniversal (W : MorphismProperty C) (left : Bool)
    (D : Type u') [Category.{v'} D] : Prop :=
  ∀ (F : C ⥤ D) (r : ∀ ⦃X Y : C⦄ (f : X ⟶ Y), W f → (F.obj Y ⟶ F.obj X)),
    (∀ ⦃X Y : C⦄ (f : X ⟶ Y) (hf : W f), Law left (F.map f) (r f hf)) →
    ∃! G : Adjoin W left ⥤ D, ∃ h : incl W left ⋙ G = F,
      ∀ ⦃X Y : C⦄ (f : X ⟶ Y) (hf : W f),
        G.map (reverse W left f hf) =
          eqToHom (Functor.congr_obj h Y) ≫ r f hf ≫ eqToHom (Functor.congr_obj h X).symm

/-- The two-stage construction, starting with a left inverse if `left` is true. -/
abbrev Twice (W : MorphismProperty C) (left : Bool) :=
  Adjoin (W.strictMap (incl W left)) (!left)

/-- The functor from the original category into the two-stage construction. -/
def inclTwice (W : MorphismProperty C) (left : Bool) : C ⥤ Twice W left :=
  incl W left ⋙ incl (W.strictMap (incl W left)) (!left)

/-- The comparison functors are strict inverses and commute with the functors from `C`. -/
def IsomorphicOver {A : Type uA} [Category.{vA} A] {B : Type uB} [Category.{vB} B]
    (L : C ⥤ A) (R : C ⥤ B) : Prop :=
  ∃ (F : A ⥤ B) (G : B ⥤ A),
    L ⋙ F = R ∧ R ⋙ G = L ∧ F ⋙ G = 𝟭 A ∧ G ⋙ F = 𝟭 B

theorem main : ∀ (W : MorphismProperty C) (left : Bool),
    (∀ ⦃X Y : C⦄ (f : X ⟶ Y) (hf : W f),
      Law left ((incl W left).map f) (reverse W left f hf)) ∧
    (∀ (D : Type u') [Category.{v'} D], OneSidedUniversal W left D) ∧
    IsomorphicOver (inclTwice W left) W.Q := by
  sorry

end OMA.S_mo_288887
