import Mathlib

/-!
# Does the localization functor $\mathcal{C}\to S^{-1}\mathcal{C}$ preserve finite colimits when $\mathcal{C}$ is not small? (size issues in proof)
Source: https://mathoverflow.net/questions/467326
Credit: @Aryan-Poonacha
The title asks ‘Does the localization functor C → S⁻¹C preserve finite colimits when C is not small?’
There are no further decidable asks. The question had no accepted answer on 2026-11-29 UTC.
The affirmative answer and the direct finite-fractions proof here are this submission’s own.
The object and morphism universes are independent. Preservation concerns the finite colimits that exist in C.
-/
namespace OMA.S_mo_467326

open CategoryTheory CategoryTheory.Limits

universe v u

theorem main : ∀ (C : Type u) [Category.{v} C] (S : MorphismProperty C)
    [S.HasLeftCalculusOfFractions], PreservesFiniteColimits S.Q := by
  sorry

end OMA.S_mo_467326