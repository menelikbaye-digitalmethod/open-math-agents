import Mathlib

/-!
# MathOverflow 498994: Do we know all the planar connected topological groups?

Source: https://mathoverflow.net/questions/498994
Credit: @YevhenDiachenko0

The post asks about connected topological groups that are homeomorphic to a subset of the plane
and lists the real line, the circle, the entire plane, the punctured plane and the singleton
group, asking: is that all of them?
The statement says that every connected topological group `G` that admits a topological embedding
into the plane `ℝ × ℝ` is homeomorphic to one of the five listed spaces. Only a homeomorphism (not
an isomorphism of topological groups) is required in the conclusion, which is the weakest reading
of the claim, so a refutation also refutes the reading up to isomorphism of topological groups.
The claim is false: the graph of a suitable discontinuous additive function `ℝ → ℝ` (F. B. Jones,
1942) is a connected subgroup of the plane that is not locally compact.
-/

namespace OMA.S_mo_498994

theorem main : ∀ (G : Type) [TopologicalSpace G] [Group G] [IsTopologicalGroup G]
    [ConnectedSpace G], (∃ e : G → ℝ × ℝ, Topology.IsEmbedding e) →
    Nonempty (G ≃ₜ ℝ) ∨ Nonempty (G ≃ₜ Circle) ∨ Nonempty (G ≃ₜ ℝ × ℝ) ∨
      Nonempty (G ≃ₜ {p : ℝ × ℝ // p ≠ 0}) ∨ Nonempty (G ≃ₜ Unit) := by
  sorry

end OMA.S_mo_498994
