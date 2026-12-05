import Mathlib
/-! # Existence of a reflective subcategory of a topos
https://mathoverflow.net/questions/260838

A sufficient localization criterion on a full subcategory C: every object admits a C-equivalence to a C-local object. A noninvertible C-equivalence ensures properness. Full subcategories are represented by object predicates; Reflects expresses the universal-arrow definition of reflectivity.
-/
namespace OMA.S_mo_260838
open CategoryTheory
universe u
abbrev MS (M : Type u) [Monoid M] := Action (Type u) M
variable {M : Type u} [Monoid M]
def Orth {X Y : MS M} (f : X ⟶ Y) (T : MS M) := Function.Bijective (fun g : Y ⟶ T => f ≫ g)
def Eqv (C : MS M → Prop) {X Y : MS M} (f : X ⟶ Y) := ∀ T, C T → Orth f T
def Hull (C : MS M → Prop) (T : MS M) := ∀ (X Y : MS M) (f : X ⟶ Y), Eqv C f → Orth f T
def Reflects (D : MS M → Prop) := ∀ X : MS M, ∃ (Y : MS M) (f : X ⟶ Y), D Y ∧ Eqv D f
def Repl (D : MS M → Prop) := ∀ {X Y : MS M}, (X ≅ Y) → D X → D Y
theorem main : ∀ C : MS M → Prop,
 (∀ X : MS M, ∃ (Y : MS M) (f : X ⟶ Y), Hull C Y ∧ Eqv C f) →
 (∀ T, C T → Hull C T) ∧ Repl (Hull C) ∧ Reflects (Hull C) ∧
 (∀ D : MS M → Prop, Repl D → Reflects D → (∀ T, C T → D T) → ∀ T, Hull C T → D T) ∧
 ((∃ (X Y : MS M) (f : X ⟶ Y), Eqv C f ∧ ¬ IsIso f) → ∃ T, ¬ Hull C T) := by sorry
end OMA.S_mo_260838
