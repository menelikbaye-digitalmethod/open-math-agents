import Mathlib

/-!
# Inner, outer, and total automorphisms under a group covering
Source: https://mathoverflow.net/questions/405534

For a connected covering group, a surjective covering homomorphism
induces an isomorphism of inner automorphism groups. Its discrete kernel
is the property of the covering used in this result.

Total and outer automorphism groups can differ. The real line covers the
additive circle. Both groups are abelian, so their outer automorphism
groups are their total automorphism groups. The circle's continuous
automorphisms square to the identity, whereas doubling on the line does not.
-/

namespace OMA.S_mo_405534

theorem main :
    (∀ {G H : Type*} [Group G] [Group H] [TopologicalSpace G] [TopologicalSpace H]
      [IsTopologicalGroup G] [ConnectedSpace G] (q : G →* H)
      [DiscreteTopology (MonoidHom.ker q)], Function.Surjective q → Continuous q →
      ∃ e : (G ⧸ Subgroup.center G) ≃* (H ⧸ Subgroup.center H),
        ∀ g, e (QuotientGroup.mk g) = QuotientGroup.mk (q g)) ∧
    (IsCoveringMap ((↑) : ℝ → AddCircle (1 : ℝ)) ∧
      ¬ ∃ e : (ℝ ≃ₜ+ ℝ) ≃ (AddCircle (1 : ℝ) ≃ₜ+ AddCircle (1 : ℝ)),
        ∀ a b, e (a.trans b) = (e a).trans (e b)) := by
  sorry

end OMA.S_mo_405534
