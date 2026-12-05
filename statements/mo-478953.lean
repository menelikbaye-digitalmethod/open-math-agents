import Mathlib

/-!
# MathOverflow 478953

Source: https://mathoverflow.net/questions/478953

Let `G` be a Lie group and `H` a connected subgroup of `G`. If the
quotient of the normalizer `N_G(H)` by `H` is finite, must `H` be closed
in `G`?
-/

open scoped Manifold ContDiff
open Subgroup

namespace OMA.S_mo_478953

theorem main :
    ∀ (g : ℕ) (G : Type)
      [Group G] [TopologicalSpace G] [T2Space G] [SecondCountableTopology G]
      [ChartedSpace (EuclideanSpace ℝ (Fin g)) G]
      [IsManifold (𝓡 g) ∞ G] [LieGroup (𝓡 g) ∞ G]
      (H : Subgroup G),
      IsConnected (H : Set G) →
      Finite (normalizer H ⧸ H.subgroupOf (normalizer H)) →
      IsClosed (H : Set G) := by
  sorry

end OMA.S_mo_478953
