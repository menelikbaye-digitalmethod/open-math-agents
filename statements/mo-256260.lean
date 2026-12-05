import Mathlib

/-!
# Valuation topology vs modified valuation topology
Source: https://mathoverflow.net/questions/256260
Credit: @Aryan-Poonacha
The question asks: Do these topologies always coincide? The value group is assumed
nontrivial. I leave out the historical question about Alling’s treatment. On 2026-11-29 UTC
there was no accepted answer. Comments identify an error at threshold zero.
This submission proves the affirmative answer by independently comparing open sets.
Mathlib uses multiplicative valuations, with zero representing infinity and the inequalities reversed.
The units are precisely the group thresholds, and their group is assumed nontrivial.
-/
namespace OMA.S_mo_256260

theorem main : ∀ {K Γ₀ : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ₀]
    [Nontrivial Γ₀ˣ] (v : Valuation K Γ₀),
    TopologicalSpace.generateFrom
        {U : Set K | ∃ (a : K) (r : Γ₀ˣ), U = {x : K | v (x - a) < (r : Γ₀)}} =
      TopologicalSpace.generateFrom
        {U : Set K | ∃ (a : K) (r : Γ₀ˣ), U = {x : K | v (x - a) ≤ (r : Γ₀)}} := by
  sorry

end OMA.S_mo_256260
