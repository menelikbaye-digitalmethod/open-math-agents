import Mathlib
/-! # Closed model category structures on complexes related to a left-exact functor
https://mathoverflow.net/questions/69058 -/
namespace OMA.S_mo_69058
open CategoryTheory Limits HomotopicalAlgebra
variable (A : Type 1) [Category.{0} A] [Abelian A]
def bbelow : ObjectProperty (CochainComplex A ℤ) := fun K => ∃ n : ℤ, ∀ i < n, IsZero (K.X i)
abbrev Plus := (bbelow A).FullSubcategory
variable {A} {B : Type 1} [Category.{0} B] [Abelian B]
def Adapted (F : A ⥤ B) [F.Additive] (R : A → Prop) : Prop :=
  (∀ {J : Type} (D : Discrete J ⥤ A) (c : Cocone D), IsColimit c → (∀ j, R (D.obj j)) → R c.pt) ∧
  (∀ K : Plus A, (∀ i, R (K.obj.X i)) → K.obj.Acyclic → ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj K.obj).Acyclic) ∧
  (∀ X : A, ∃ Y : A, R Y ∧ ∃ f : X ⟶ Y, Mono f)
theorem main : ∀ (A B : Type 1) [Category.{0} A] [Abelian A] [Category.{0} B] [Abelian B]
    (F : A ⥤ B) [F.Additive] [PreservesFiniteLimits F] (R : A → Prop), Adapted F R →
    ∃ _m : ModelCategory (Plus A), (∀ (X Y : Plus A) (f : X ⟶ Y), WeakEquivalence f ↔ QuasiIso f.hom) ∧
      ∀ X : Plus A, IsCofibrant X → ∀ i, R (X.obj.X i) := by sorry
end OMA.S_mo_69058
