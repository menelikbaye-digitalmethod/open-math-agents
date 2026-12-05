import Mathlib

namespace OMA.S_mo_226692

/-- https://mathoverflow.net/questions/226692
For a group acting transitively with nested stabilizers H≤K of finite index, the
number of points in G/K divides the number of points in G/H (and is no
larger). Thus this is a necessary condition for realizing finite discrete
manifolds as such simultaneous homogeneous spaces. It is not a general
classification for positive-dimensional Lie groups. -/
theorem main : ∀ (G : Type) [Group G] (H K : Subgroup G) [H.FiniteIndex] (h : H ≤ K),
    K.index ∣ H.index ∧ K.index ≤ H.index := by
  sorry

end OMA.S_mo_226692
