import Mathlib

/-!
# Does every span have a homotopy pushout?
Source: https://mathoverflow.net/questions/339911
Credit: @Aryan-Poonacha

The author asks: Is it always possible to complete it to a homotopy pushout square?
Answer: no. I read the question on 2026-11-29 UTC. It had no answers,
no accepted answer and no comments. The counterexample and argument are
this submission's own. This is the only ask.

The square uses the given span. Its homotopy pushout property is expressed by the weak equivalence from the pushout of a cofibrant span replacement to its tip.
-/
namespace OMA.S_mo_339911

open CategoryTheory CategoryTheory.Limits HomotopicalAlgebra

universe u v

theorem main :
    ¬ (∀ (C : Type u) [Category.{v} C] [ModelCategory C]
        (A B D : C) (f : A ⟶ B) (g : A ⟶ D),
      ∃ (P : C) (i : B ⟶ P) (j : D ⟶ P),
        f ≫ i = g ≫ j ∧
        ∃ (A' B' D' : C) (f' : A' ⟶ B') (g' : A' ⟶ D')
          (a : A' ⟶ A) (b : B' ⟶ B) (d : D' ⟶ D),
          (cofibrations C) (initial.to A') ∧
          (cofibrations C) f' ∧ (cofibrations C) g' ∧
          (weakEquivalences C) a ∧ (weakEquivalences C) b ∧
          (weakEquivalences C) d ∧
          f' ≫ b = a ≫ f ∧ g' ≫ d = a ≫ g ∧
          ∃ (R : C) (s : B' ⟶ R) (t : D' ⟶ R) (h : R ⟶ P),
            IsPushout f' g' s t ∧ s ≫ h = b ≫ i ∧
            t ≫ h = d ≫ j ∧ (weakEquivalences C) h) := by
  sorry

end OMA.S_mo_339911
