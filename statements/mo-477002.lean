import Mathlib

/-! # Equivalence of fibrations
https://mathoverflow.net/questions/477002 -/

namespace OMA.S_mo_477002
open CategoryTheory
abbrev B := Fin 2
abbrev D := Discrete Bool
abbrev zeroProp {C : Type*} [Category C] (p : C ⥤ B) : ObjectProperty C := fun x => p.obj x = 0
abbrev ZeroFiber {C : Type*} [Category C] (p : C ⥤ B) := (zeroProp p).FullSubcategory

def IsCart {C : Type*} [Category C] (p : C ⥤ B) {x y : C} (u : x ⟶ y) : Prop :=
  ∀ (z : C) (v : z ⟶ y) (g : p.obj z ⟶ p.obj x),
    g ≫ p.map u = p.map v → ∃! w : z ⟶ x, w ≫ u = v ∧ p.map w = g

def IsFib {C : Type*} [Category C] (p : C ⥤ B) : Prop :=
  ∀ (y : C) (b : B) (f : b ⟶ p.obj y),
    ∃ (x : C) (u : x ⟶ y) (h : p.obj x = b), p.map u = eqToHom h ≫ f ∧ IsCart p u

/-- Counterexample to transporting the Fib exponential into Cat/B.
Take P to be the inclusion of 0 and Q the constant discrete two-point
fibration. Functors over B into Q are recorded by their second projection;
such functors always preserve cartesian arrows. Pullback along P is the
full subcategory on the objects over 0. Restriction exhibits Q itself as
the Fib exponential, but fails in the slice. All these hom categories are
discrete, so the bijections encode equivalences. The final conjunct witnesses
non-fullness on arrows between fibrations. -/
theorem main :
    (∀ (C : Type) [Category C] (p : C ⥤ B), IsFib p →
      Function.Bijective (fun F : C ⥤ D => (zeroProp p).ι ⋙ F)) ∧
    ¬ Function.Bijective (fun F : Discrete Unit ⥤ D =>
      (zeroProp ((Functor.const (Discrete Unit)).obj (1 : B))).ι ⋙ F) ∧
    ∃ (C E : Type) (_ : Category.{0} C) (_ : Category.{0} E) (p : C ⥤ B) (q : E ⥤ B) (T : C ⥤ E),
      IsFib p ∧ IsFib q ∧ T ⋙ q = p ∧ ∃ (x y : C) (u : x ⟶ y), IsCart p u ∧ ¬ IsCart q (T.map u) := by sorry
end OMA.S_mo_477002
