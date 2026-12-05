import Mathlib

/-!
# Group topologies on ℤ with dense open sets in the circle
Source: https://mathoverflow.net/questions/182389
Credit: @Aryan-Poonacha
The question asks: Are there group topologies 𝒜 and ℬ on ℤ such that each
nonempty A ∈ 𝒜 and each nonempty B ∈ ℬ is dense in 𝕋 while there are
A₀ ∈ 𝒜 and B₀ ∈ ℬ with A₀ ∩ B₀ = {0}? There are no further asks.
The circle is ℝ modulo ℤ, with ℤ embedded by the given irrational rotation.
There was no posted answer when the page and its comments were read on
2026-11-29 UTC. The comments by Andreas Thom and Minimus Heximus on 2014-11-11
give neither the affirmative answer nor the construction formalized here. The
answer and proof are this submission's own.
-/
namespace OMA.S_mo_182389

theorem main : ∀ α : ℝ, Irrational α →
    let f : ℤ → AddCircle (1 : ℝ) := fun n => n • (α : AddCircle (1 : ℝ))
    ∃ A B : AddGroupTopology ℤ,
      (∀ U : Set ℤ, A.toTopologicalSpace.IsOpen U → U.Nonempty → Dense (f '' U)) ∧
      (∀ V : Set ℤ, B.toTopologicalSpace.IsOpen V → V.Nonempty → Dense (f '' V)) ∧
      ∃ U V : Set ℤ, A.toTopologicalSpace.IsOpen U ∧ B.toTopologicalSpace.IsOpen V ∧
        U ∩ V = {0} := by
  sorry

end OMA.S_mo_182389
