import Mathlib
/-!
# Frobenius algebras and traces of modules

Source: https://mathoverflow.net/questions/383061
Credit: @Aryan-Poonacha

Q1 asks: Is it enough to conclude that A has a structure of a Frobenius algebra
in C? Where the comultiplication would be obtained by dualizing the multiplication?
I omit Q2 on traces and Q3 on the forgetful functor. There was no accepted answer on
2026-11-29. Maxime Ramzi's answer of 2021-02-27 treats Q1 under the extra hypothesis
of dualizability. The answer to the unrestricted Q1 and the proof here are this
submission's own.

The curried pairing is the morphism from A to its internal dual. In a closed
symmetric monoidal category, tensoring on either side preserves colimits as a
left adjoint. The two displayed identities are the Frobenius laws.
-/
namespace OMA.S_mo_383061

open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.BraidedCategory

theorem main :
    ¬ (∀ (C : Type 1) [Category.{0} C] [MonoidalCategory C]
        [SymmetricCategory C] [MonoidalClosed C] [Limits.HasColimits.{0} C]
        (A : C) (alg : MonObj A) (p : A ⟶ 𝟙_ C),
        let m := @MonObj.mul C _ _ A alg
        (β_ A A).hom ≫ m = m →
        IsIso (MonoidalClosed.curry (m ≫ p)) →
        ∃ d : ComonObj A,
          let δ := @ComonObj.comul C _ _ A d
          m ≫ δ = (δ ▷ A) ≫ (α_ A A A).hom ≫ (A ◁ m) ∧
          m ≫ δ = (A ◁ δ) ≫ (α_ A A A).inv ≫ (m ▷ A)) := by
  sorry

end OMA.S_mo_383061
