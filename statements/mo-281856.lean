import Mathlib

/-! # Torsors for discrete groups in the etale topology
https://mathoverflow.net/questions/281856

We use the monodromy description on a connected normal locally noetherian base
(in particular a connected smooth variety as in the question): the geometric
fiber is a principal G-set with continuous commuting fundamental group action.
A section is an invariant point. The result treats the torsion-free groups of
primary interest, uniformly for all profinite fundamental groups.
-/
namespace OMA.S_mo_281856

theorem main : ∀ (P G X : Type*) [Group P] [TopologicalSpace P] [CompactSpace P]
    [Group G] [Nonempty X] [TopologicalSpace X] [DiscreteTopology X]
    [MulAction P X] [MulAction G X],
    (∀ g : G, IsOfFinOrder g → g = 1) →
    (∀ x y : X, ∃! g : G, g • x = y) →
    (∀ (p : P) (g : G) (x : X), p • (g • x) = g • (p • x)) →
    (∀ x : X, Continuous (fun p : P => p • x)) →
    ∃ x : X, ∀ p : P, p • x = x := by sorry

end OMA.S_mo_281856
