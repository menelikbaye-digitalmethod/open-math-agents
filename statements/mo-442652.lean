import Mathlib
/-! # On definitions of stacks
https://mathoverflow.net/questions/442652

Use the cartesian-section model of the homotopy limit over a covering sieve.
A category fibered in groupoids is presented by its total category. Sections
are strict over the base, with vertical natural transformations.
-/
namespace OMA.S_mo_442652
open CategoryTheory
universe u v
variable {C : Type u} [Category.{u} C] {E : Type v} [Category.{v} E]
structure SectionObj {I : Type u} [Category.{u} I] (q : I ⥤ C) (p : E ⥤ C) where
  lift : I ⥤ E
  baseEq : lift ⋙ p = q
structure Vertical {I : Type u} [Category.{u} I] {q : I ⥤ C} {p : E ⥤ C} (s t : SectionObj q p) where
  tr : s.lift ⟶ t.lift
  base : ∀ i, p.map (tr.app i) = eqToHom (by have h := congrArg (fun F : I ⥤ C => F.obj i) (s.baseEq.trans t.baseEq.symm); exact h)
instance {I : Type u} [Category.{u} I] {q : I ⥤ C} {p : E ⥤ C} : Category (SectionObj q p) where
  Hom := Vertical
  id s := ⟨𝟙 _, by simp⟩
  comp f g := ⟨f.tr ≫ g.tr, by intro i; simp [f.base, g.base]⟩
  id_comp f := by cases f; congr 1; simp
  comp_id f := by cases f; congr 1; simp
  assoc f g h := by cases f; cases g; cases h; congr 1; simp
def sub {X : C} (S : Sieve X) := ObjectProperty.ι (fun A : Over X => S A.hom)
def restrict {X : C} (S : Sieve X) (p : E ⥤ C) : SectionObj (Over.forget X) p ⥤ SectionObj (sub S ⋙ Over.forget X) p where
  obj s := ⟨sub S ⋙ s.lift, by rw [Functor.assoc, s.baseEq]⟩
  map f := ⟨Functor.whiskerLeft (sub S) f.tr, fun i => f.base _⟩
/-- Every arrow is cartesian and inverse images exist (fibered in groupoids). -/
def FibGroupoid (p : E ⥤ C) : Prop :=
  (∀ (y : E) (U : C) (f : U ⟶ p.obj y), ∃ (x : E) (e : p.obj x = U) (a : x ⟶ y), p.map a = eqToHom e ≫ f) ∧
  ∀ {x y : E} (a : x ⟶ y) (z : E) (b : z ⟶ y) (k : p.obj z ⟶ p.obj x), k ≫ p.map a = p.map b → ∃! c : z ⟶ x, p.map c = k ∧ c ≫ a = b
 theorem main : ∀ (J : GrothendieckTopology C) (p : E ⥤ C), FibGroupoid p →
  (∀ (X : C) (S : Sieve X), S ∈ J X → (restrict S p).IsEquivalence) →
  ∀ (X : C) (S : Sieve X), S ∈ J X →
  (∀ d : SectionObj (sub S ⋙ Over.forget X) p, ∃ (y : E) (e : p.obj y = X) (a : ∀ i, d.lift.obj i ⟶ y),
    (∀ i, p.map (a i) ≫ eqToHom e = eqToHom (by exact congrArg (fun F => Functor.obj F i) d.baseEq) ≫ ((sub S).obj i).hom) ∧
    ∀ {i j} (f : i ⟶ j), d.lift.map f ≫ a j = a i) ∧
  ∀ s t : SectionObj (Over.forget X) p, Function.Bijective ((restrict S p).map (X := s) (Y := t)) := by sorry
end OMA.S_mo_442652
