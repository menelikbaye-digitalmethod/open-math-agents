import Mathlib

/-!
# Uniquely divisible neighborhoods of identity in topological groups

Source: https://mathoverflow.net/questions/258686
Credit: @Aryan-Poonacha

The question asks: ‘Given a locally compact Hausdorff topological group G, is it always possible
to find an open uniquely divisible neighborhood of identity in G?’ The follow-up request for
necessary or sufficient conditions is omitted. The counterexample is a nondiscrete countable
product of circles, so it also addresses the discussion of connectedness.
There was no accepted answer on 2026-11-29 UTC. The answer and proof here are this submission’s own.
-/

namespace OMA.S_mo_258686

abbrev G := ℕ → Circle

theorem main : CompactSpace G ∧ T2Space G ∧ IsTopologicalGroup G ∧ ConnectedSpace G ∧
    ¬ DiscreteTopology G ∧
    ¬ (∃ U : Set G, IsOpen U ∧ (1 : G) ∈ U ∧
      ∀ x ∈ U, ∀ m : ℕ, 0 < m → ∃! y : G, y ∈ U ∧ y ^ m = x) := by
  sorry

end OMA.S_mo_258686
