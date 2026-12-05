import Mathlib

/-!
# Torsion in profinite groups

Source: https://mathoverflow.net/questions/196154
Credit: @journeyseeker29-dotcom

The question asks: is there a finitely generated profinite group `G` with a closed subgroup `K`
of infinite index such that for every `g ∈ G` there is some `n ∈ ℕ` with `g ^ n ∈ K`?
(A second part asks whether `G` can moreover be pro-`p`; here we state the primary question.)

## Formalization notes

* A profinite group is a compact, Hausdorff, totally disconnected topological group.
* Finitely generated is meant topologically, as is standard for profinite groups: some finite
  subset generates a dense subgroup.
* `n` ranges over positive integers (`n = 0` would make the condition vacuous since `g ^ 0 = 1`).
* Infinite index is `¬ K.FiniteIndex` (equivalently `K.index = 0` in Mathlib's convention).
* The question is stated in the affirmative direction (existence), as asked.
-/

namespace OMA.S_mo_196154

theorem main :
    ∃ (G : Type) (_ : Group G) (_ : TopologicalSpace G) (_ : IsTopologicalGroup G)
      (_ : CompactSpace G) (_ : T2Space G) (_ : TotallyDisconnectedSpace G),
      (∃ S : Finset G, (Subgroup.closure (S : Set G)).topologicalClosure = ⊤) ∧
      ∃ K : Subgroup G, IsClosed (K : Set G) ∧ ¬ K.FiniteIndex ∧
        ∀ g : G, ∃ n : ℕ, 0 < n ∧ g ^ n ∈ K := by
  sorry

end OMA.S_mo_196154
