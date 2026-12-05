import Mathlib

/-!
# Simple subquotients, AB6 and finite generation

The category of sheaves of rational vector spaces on the rational line
gives a Grothendieck category satisfying (S) and failing AB6.

Sheaves of rational vector spaces on the real line give a Grothendieck
category satisfying (S) and AB6 which is not locally finitely generated.

Question: Aurélien Djament.
Source: https://mathoverflow.net/questions/403013
Formalization: Maurizio Parton with Codex.
-/

open CategoryTheory CategoryTheory.Limits TopologicalSpace

namespace OMA.S_mo_403013

noncomputable abbrev Sheaves (X : TopCat.{0}) := TopCat.Sheaf (ModuleCat.{0} ℚ) X

noncomputable instance sheafSubobjectLattice {X : TopCat.{0}} {F : Sheaves X} :
    CompleteLattice (Subobject F) :=
  CategoryTheory.Subobject.instCompleteLattice.{0, 0, 1}

def HasSimpleSubquotients (X : TopCat) : Prop :=
  ∀ F : Sheaves X, ¬ IsZero F →
    ∃ (A : Subobject F) (S : Sheaves X) (p : (A : Sheaves X) ⟶ S), Simple S ∧ Epi p

def SheafAB6 (X : TopCat) : Prop :=
  ∀ (F : Sheaves X) (J : Type) (I : J → Type) (S : ∀ j, I j → Subobject F),
    (∀ j, Nonempty (I j)) →
    (∀ j, Directed (· ≤ ·) (S j)) →
    (⨅ j, ⨆ i, S j i) = ⨆ f : (j : J) → I j, ⨅ j, S j (f j)

def SheafFinitelyGenerated {X : TopCat} (F : Sheaves X) : Prop :=
  ∀ (I : Type) (S : I → Subobject F), Nonempty I → Directed (· ≤ ·) S →
    (⨆ i, S i) = ⊤ → ∃ i, S i = ⊤

def SheafLocallyFinitelyGenerated (X : TopCat) : Prop :=
  ∃ (I : Type) (G : I → Sheaves X), (∀ i, SheafFinitelyGenerated (G i)) ∧
    ∀ ⦃F H : Sheaves X⦄ (f : F ⟶ H), f ≠ 0 →
      ∃ (i : I) (a : G i ⟶ F), a ≫ f ≠ 0

theorem main :
    (IsGrothendieckAbelian.{0} (Sheaves (TopCat.of ℚ)) ∧
      HasSimpleSubquotients (TopCat.of ℚ) ∧ ¬ SheafAB6 (TopCat.of ℚ)) ∧
    (IsGrothendieckAbelian.{0} (Sheaves (TopCat.of ℝ)) ∧
      HasSimpleSubquotients (TopCat.of ℝ) ∧ SheafAB6 (TopCat.of ℝ) ∧
      ¬ SheafLocallyFinitelyGenerated (TopCat.of ℝ)) := by
  sorry

end OMA.S_mo_403013
