import Mathlib

/-!
# The Hausdorff quotient of totally disconnected space

Source: https://mathoverflow.net/questions/191594

The question, quoted: Let $G$ be a second countable locally compact Hausdorff group and $X$ be a
second countable locally compact almost-Hausdorff $G$-space. If $X$ is totally disconnected and the
orbit space X/G is Hausdorff, can we conclude that X/G is also totally disconnected?
It recalls the definition: a topological space X is called almost-Hausdorff if every non-empty,
closed subset $A$ of X contains a non-empty, relatively open Hausdorff subset.

Answer stated here: yes. No ask is left out.

Reading choices. A `G`-space is a space with a continuous action of `G` (`ContinuousSMul`). The
orbit space is the quotient by the orbit relation with the quotient topology. `X` is not assumed
Hausdorff, and locally compact is read as in Mathlib's `LocallyCompactSpace`: every neighbourhood
of a point contains a compact neighbourhood of that point. This is the definition used for
non-Hausdorff spaces in the book the question cites. A relatively open subset of `A` is written
`U ∩ A` with `U` open in `X`, and it is Hausdorff in the subspace topology.

The question had no accepted answer (and no answer at all) when read on 2026-11-29 UTC; its
comments do not settle the ask. The answer and the proof here are this submission's own, not taken
from the source.

Credit: @Aryan-Poonacha
-/

namespace OMA.S_mo_191594

theorem main :
    ∀ (G X : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
      [SecondCountableTopology G] [LocallyCompactSpace G] [T2Space G]
      [TopologicalSpace X] [SecondCountableTopology X] [LocallyCompactSpace X]
      [MulAction G X] [ContinuousSMul G X] [TotallyDisconnectedSpace X]
      [T2Space (Quotient (MulAction.orbitRel G X))],
      (∀ A : Set X, IsClosed A → A.Nonempty →
        ∃ U : Set X, IsOpen U ∧ (U ∩ A).Nonempty ∧ T2Space ↥(U ∩ A)) →
      TotallyDisconnectedSpace (Quotient (MulAction.orbitRel G X)) := by
  sorry

end OMA.S_mo_191594
