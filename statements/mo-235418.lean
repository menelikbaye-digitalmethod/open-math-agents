import Mathlib

/-!
# Transitivity for algebraic extensions of integral domains

Source: https://mathoverflow.net/questions/235418

Quoted ask: Let R₁ ⊆ R₂ ⊆ R₃ be integral domains such that R₁ ⊆ R₂ and R₂ ⊆ R₃ are
algebraic extensions. In this case I want to prove that the extension R₁ ⊆ R₃ is also algebraic.

There are no asks left out. The question had no accepted answer and no posted answer.
The comments were read on 2026-11-29 UTC. The answer and argument follow the comments by
darij grinberg on 2016-04-06 reducing the claim to the tower law and identifying that law as
transitivity of algebraic extensions. The Lean formalization is this submission's own.

Credit: @Aryan-Poonacha

The inclusions are represented by injective algebra maps forming a scalar tower.
-/
namespace OMA.S_mo_235418

theorem main : ∀ (R1 R2 R3 : Type*) [CommRing R1] [CommRing R2] [CommRing R3]
    [IsDomain R1] [IsDomain R2] [IsDomain R3]
    [Algebra R1 R2] [Algebra R2 R3] [Algebra R1 R3] [IsScalarTower R1 R2 R3],
    Function.Injective (algebraMap R1 R2) →
    Function.Injective (algebraMap R2 R3) →
    Algebra.IsAlgebraic R1 R2 → Algebra.IsAlgebraic R2 R3 →
    Algebra.IsAlgebraic R1 R3 := by
  sorry

end OMA.S_mo_235418
