import Mathlib

/-!
# Is multiplication by the center an open map?
Source: https://mathoverflow.net/questions/293723
Credit: @Aryan-Poonacha
Is the product map

$$H \times Z \rightarrow G$$

necessarily an open map?
The source had no accepted answer on 2026-11-29. The answer and proof here
are this submission’s own. The last sentence rephrases the same question
in terms of the quotient topology.

Both subgroups carry their subspace topologies. The factorization hypothesis expresses HZ(G) = G.
-/
namespace OMA.S_mo_293723

universe u

theorem main :
    ¬ (∀ (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
        [T2Space G] (H : Subgroup G),
      IsClosed (H : Set G) →
      (∀ g : G, ∃ h : H, ∃ z : Subgroup.center G, (h : G) * (z : G) = g) →
      IsOpenMap (fun p : H × Subgroup.center G => (p.1 : G) * (p.2 : G))) := by
  sorry

end OMA.S_mo_293723
