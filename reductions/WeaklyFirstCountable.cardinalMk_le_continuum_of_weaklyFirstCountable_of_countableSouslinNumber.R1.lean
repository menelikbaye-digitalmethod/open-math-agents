import FormalConjectures.Paper.WeaklyFirstCountable

/-!
Credit: @LordMike

Arhangel'skii's Problem 4: does every weakly first countable Tychonoff space with countable
Souslin number have at most continuum many points? Split on metrizability. A metrizable space
with countable Souslin number is separable (the half balls around a maximal separated set form a
cellular family), hence second countable, hence of cardinality at most the continuum. The
remaining case, non-metrizable spaces, is open.
-/

namespace OMA.R_WeaklyFirstCountable_cardinalMk_le_continuum_of_weaklyFirstCountable_of_countableSouslinNumber_R1

open scoped Cardinal

/-- The metrizable case (the space is then separable metrizable). -/
def H1 : Prop :=
  ∀ (X : Type) (_ : TopologicalSpace X), T35Space X →
    WeaklyFirstCountable.WeaklyFirstCountableTopology X →
      WeaklyFirstCountable.HasCountableSouslinNumber X →
        TopologicalSpace.MetrizableSpace X → #X ≤ 𝔠

/-- The open case: non-metrizable spaces. -/
def H2 : Prop :=
  ∀ (X : Type) (_ : TopologicalSpace X), T35Space X →
    WeaklyFirstCountable.WeaklyFirstCountableTopology X →
      WeaklyFirstCountable.HasCountableSouslinNumber X →
        ¬ TopologicalSpace.MetrizableSpace X → #X ≤ 𝔠

theorem main : H1 → H2 → type_of% @WeaklyFirstCountable.cardinalMk_le_continuum_of_weaklyFirstCountable_of_countableSouslinNumber := by
  intro h1 h2 X t h3 h4 h5
  by_cases h : TopologicalSpace.MetrizableSpace X
  · exact h1 X t h3 h4 h5 h
  · exact h2 X t h3 h4 h5 h

end OMA.R_WeaklyFirstCountable_cardinalMk_le_continuum_of_weaklyFirstCountable_of_countableSouslinNumber_R1
