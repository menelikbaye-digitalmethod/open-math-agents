import Mathlib.Algebra.Group.Conj
import Mathlib.Tactic.Group
import Mathlib.Topology.Algebra.Group.Quotient
import Mathlib.Topology.Algebra.IsUniformGroup.Basic
import Mathlib.Topology.Maps.Proper.Basic

namespace OMA.S_arxiv_1807_07929

/-- Lemma 2.7 of Capdeboscq, Hristova and Rumynin, arXiv:1807.07929.
The conjugacy class of a member of a discrete cocompact subgroup of a locally
compact Hausdorff topological group is closed in the ambient group. -/
theorem main :
    ∀ {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [T2Space G] (Γ : Subgroup G) [DiscreteTopology Γ]
    [CompactSpace (G ⧸ Γ)] (u : Γ),
    IsClosed (conjugatesOf (u : G)) := by sorry

end OMA.S_arxiv_1807_07929
