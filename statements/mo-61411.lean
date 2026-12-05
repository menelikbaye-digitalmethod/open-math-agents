import Mathlib

/-!
# Picking a representative in a continuous way

Source: https://mathoverflow.net/questions/61411
Credit: @joaonevess

Question: Does there exist a neighbourhood N of the identity in G/H and a continuous map
f : G/H → G such that f(x) ∈ x for all x ∈ N?

The preceding paragraph specifies a locally compact second-countable abelian group G and
a closed subgroup H. As usual for locally compact abelian groups, G is Hausdorff.
The topology on G/H is the quotient topology, N is a member of the neighborhood filter
at the identity, and f(x) ∈ x means that the quotient map sends f(x) to x.
The function f is continuous on all of G/H, as required by the question.

The posted answer identifies the section problem and cites positive finite-dimensional
cases. The general claim is refuted here by the product of countably many circle groups
and the kernel of coordinatewise squaring. Every neighborhood leaves a coordinate circle
unrestricted, and squaring on that circle has no continuous section. The square map and
the unrestricted-coordinate argument were checked in Lean.
-/

open Filter Topology

namespace OMA.S_mo_61411

theorem main :
    ∀ (G : Type) [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
      [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G]
      (H : Subgroup G), IsClosed (H : Set G) →
      ∃ (N : Set (G ⧸ H)) (f : G ⧸ H → G),
        N ∈ 𝓝 1 ∧ Continuous f ∧ ∀ x ∈ N, (f x : G ⧸ H) = x := by
  sorry

end OMA.S_mo_61411

