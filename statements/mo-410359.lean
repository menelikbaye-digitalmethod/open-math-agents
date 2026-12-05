import Mathlib
/-!
# The Kleisli category of a monoidal monad
Source: https://mathoverflow.net/questions/410359
Credit: @Aryan-Poonacha
Ask: ‘Does it holds that if (T,η,μ) is a monoidal monad on C [...] then Kl(T) is
symmetric monoidal with diagonals?’ The later requests about the calculation and Markov
categories are omitted. The counterexample uses the usual symmetric cartesian category of types.
There was no accepted answer on 2026-11-29 UTC. The answer and proof here are this submission’s own.
-/
namespace OMA.S_mo_410359

open CategoryTheory
open scoped MonoidalCategory

universe v u

def HasDiagonals (C : Type u) [Category.{v} C] [MonoidalCategory C] : Prop :=
  ∃ (e : ∀ X : C, X ⟶ 𝟙_ C) (d : ∀ X : C, X ⟶ X ⊗ X),
    (∀ (X Y : C) (f : X ⟶ Y), f ≫ e Y = e X) ∧
    (∀ (X Y : C) (f : X ⟶ Y), f ≫ d Y = d X ≫ (f ⊗ₘ f)) ∧
    (∀ X : C, d X ≫ (e X ⊗ₘ 𝟙 X) ≫ (λ_ X).hom = 𝟙 X) ∧
    (∀ X : C, d X ≫ (𝟙 X ⊗ₘ e X) ≫ (ρ_ X).hom = 𝟙 X)

theorem main : HasDiagonals (Type) ∧
    ∃ T : CategoryTheory.Monad (Type), ∃ lm : (T : (Type) ⥤ (Type)).LaxMonoidal,
      letI := lm
      T.η.IsMonoidal ∧ T.μ.IsMonoidal ∧
      ¬ (∃ m : MonoidalCategory (Kleisli T),
        letI := m
        Nonempty (SymmetricCategory (Kleisli T)) ∧ HasDiagonals (Kleisli T)) := by
  sorry

end OMA.S_mo_410359
