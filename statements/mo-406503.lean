import Mathlib

/-! # 2-morphisms between circuits in a monoidal category
Source: https://mathoverflow.net/questions/406503

There is no specified notion of 2-cell in a bare monoidal category. One choice
for FD-Hilb is its locally discrete extension, with only equality 2-cells.
For a richer example use categories, functors and natural transformations:
transformations compose both along wires and in parallel (Cartesian product),
so they apply to circuits built by arbitrary serial and parallel composition.
Constant functors embed every hom-set of every category faithfully into such
2-cells; these are not restricted to equality witnesses. These algebraic
constructions do not assert a particular surface-diagram calculus.
-/
namespace OMA.S_mo_406503

structure FDHilb where
  carrier : Type
  [normed : NormedAddCommGroup carrier]
  [inner : InnerProductSpace ℂ carrier]
  [finite : FiniteDimensional ℂ carrier]

instance (X : FDHilb) : NormedAddCommGroup X.carrier := X.normed
instance (X : FDHilb) : InnerProductSpace ℂ X.carrier := X.inner
instance (X : FDHilb) : FiniteDimensional ℂ X.carrier := X.finite

instance : CategoryTheory.Category FDHilb where
  Hom X Y := X.carrier →ₗ[ℂ] Y.carrier
  id X := LinearMap.id
  comp f g := g.comp f

open CategoryTheory
open MonoidalCategory
universe u v

/-- Two choices of 2-cells, including serial and parallel circuit operations. -/
theorem main :
    (∀ (C : Type u) [Category.{v} C],
      Nonempty (Bicategory.{v,v} (LocallyDiscrete C)) ∧
      ∀ (X Y : LocallyDiscrete C) (f g : X ⟶ Y),
        (Nonempty (f ⟶ g) ↔ f = g) ∧ Subsingleton (f ⟶ g)) ∧
    (Nonempty (Bicategory.{0,0} (LocallyDiscrete FDHilb)) ∧
      ∀ (X Y : FDHilb) (f g : X.carrier →ₗ[ℂ] Y.carrier),
        Nonempty ((Discrete.mk f : LocallyDiscrete.mk X ⟶ LocallyDiscrete.mk Y) ⟶
          Discrete.mk g) ↔ f = g) ∧
    (∀ (C : Type u) [Category.{v} C] [MonoidalCategory C]
      (A B D E : C) (f f' : A ⟶ B) (g g' : D ⟶ E),
      Nonempty (Discrete.mk f ⟶ Discrete.mk f') →
      Nonempty (Discrete.mk g ⟶ Discrete.mk g') →
      Nonempty (Discrete.mk (f ⊗ₘ g) ⟶ Discrete.mk (f' ⊗ₘ g'))) ∧
    (∀ (A B C D : Type u) [Category.{v} A] [Category.{v} B]
      [Category.{v} C] [Category.{v} D],
      (∀ (F G : A ⥤ B) (H I : B ⥤ C),
        (F ⟶ G) → (H ⟶ I) → Nonempty (F ⋙ H ⟶ G ⋙ I)) ∧
      (∀ (F G : A ⥤ B) (H I : C ⥤ D),
        (F ⟶ G) → (H ⟶ I) → Nonempty (F.prod H ⟶ G.prod I))) ∧
    (∀ (J C : Type u) [Category.{v} J] [Category.{v} C]
      (j : J) (X Y : C),
      Function.Injective (fun f : X ⟶ Y => (Functor.const J).map f)) := by sorry

end OMA.S_mo_406503
