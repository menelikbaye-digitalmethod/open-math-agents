import Mathlib

/-!
# The smooth-function functor on diffeological spaces is not full

Source: https://mathoverflow.net/questions/419004
Credit: @marcusbuffett

Two diffeologies on the same two-point set have the indiscrete
D-topology and the same smooth real functions, namely the constants.
Thus their sheaves of smooth real functions coincide: the whole space
and the empty set are the only opens. The resulting identity morphism
of locally ringed spaces need not arise from a smooth map of the
diffeological spaces.
-/

namespace OMA.S_mo_419004

open Diffeology

theorem main :
    ∃ D₁ D₂ : DiffeologicalSpace Bool,
      D₁.dTopology = ⊤ ∧ D₂.dTopology = ⊤ ∧
      (∀ f : Bool → ℝ, @DSmooth Bool ℝ D₁ _ f ↔ f false = f true) ∧
      (∀ f : Bool → ℝ, @DSmooth Bool ℝ D₂ _ f ↔ f false = f true) ∧
      ¬ @DSmooth Bool Bool D₁ D₂ id := by
  sorry

end OMA.S_mo_419004
