import Mathlib

/-!
# Is there a normal separable sequential `ℵ`-space with uncountable extent?

Source: https://mathoverflow.net/questions/321982
Credit: @yhay81

The question begins: "It is a classical fact from the undergraduate course of General Topology
that under CH (more precisely, under `2^{ω₁} > 𝔠`) every separable normal space has countable
extent, i.e., does not contain uncountable closed discrete subspaces." It then recalls that under
`MA + ¬CH` there are separable normal spaces of uncountable extent, and asks whether there is a
normal separable sequential `ℵ`-space with uncountable extent.

Stated here: the classical fact (Jones' lemma), with the hypothesis `2^{ℵ₀} < 2^{ℵ₁}` as a
cardinal inequality, for an arbitrary separable normal topological space. A closed discrete
subspace is a closed set carrying the discrete subspace topology.

Not stated here: the problem about sequential `ℵ`-spaces, and the remarks on Martin's axiom and
Mrówka–Isbell spaces.
-/

namespace OMA.S_mo_321982

/-- If `2^{ℵ₀} < 2^{ℵ₁}`, then every closed discrete subspace of a separable normal space is
countable. -/
theorem main :
    ∀ (X : Type) [TopologicalSpace X] [NormalSpace X] [TopologicalSpace.SeparableSpace X],
      (2 : Cardinal.{0}) ^ Cardinal.aleph0 < 2 ^ Cardinal.aleph 1 →
      ∀ D : Set X, IsClosed D → DiscreteTopology D → D.Countable := by
  sorry

end OMA.S_mo_321982
