import Mathlib

/-! # The geometric meaning of the maximal compact subgroup of the group of isometries
https://mathoverflow.net/questions/510060

Use the proper action of the identity component of the isometry group. Every maximal compact subgroup is precisely the setwise stabilizer of a compact orbit, through any prescribed point. The proper-action formulation does not require homogeneity.
-/
namespace OMA.S_mo_510060
open Set

theorem main : ∀ (G X : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [ConnectedSpace G] [T2Space G] [TopologicalSpace X] [T2Space X]
    [MulAction G X] [ContinuousSMul G X] [ProperSMul G X]
    (K : Subgroup G), IsCompact (K : Set G) →
    (∀ L : Subgroup G, K ≤ L → IsCompact (L : Set G) → L = K) →
    ∀ x : X, ∃ C : Set X, IsCompact C ∧ x ∈ C ∧
      C = (fun g : G => g • x) '' (K : Set G) ∧
      ∀ g : G, g ∈ K ↔ (fun y : X => g • y) '' C = C := by sorry
end OMA.S_mo_510060
