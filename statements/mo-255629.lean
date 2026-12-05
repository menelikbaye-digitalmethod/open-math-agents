import Mathlib

/-!
# Compact Lie group action on non-Hausdorff (but CGWH) space with Hausdorff quotient

Source: https://mathoverflow.net/questions/255629
Credit: @Aryan-Poonacha
Does this imply that $X$ is Hausdorff?
No. I read the question, the unaccepted four-point answer and the
displayed comments on 2026-11-29 UTC. Alexander Körschgen observed
on 2016-11-28 that the four-point space fails weak Hausdorffness.
The counterexample here uses two limit points of a countable discrete
set. This answer and argument are this submission's own. I use the
quotient topology and the compact Hausdorff tests in the question.
The separate question about free actions and fiber bundles is omitted.
-/

namespace OMA.S_mo_255629

open scoped Manifold ContDiff

universe u

def compactImagesClosed (X : Type u) [TopologicalSpace X] : Prop :=
  ∀ (K : Type u) [TopologicalSpace K] [CompactSpace K] [T2Space K]
    (f : K → X), Continuous f → IsClosed (Set.range f)

theorem main : ¬ (∀ (n : ℕ) (G : Type) [Group G] [TopologicalSpace G]
    [T2Space G] [CompactSpace G] [ChartedSpace (EuclideanSpace ℝ (Fin n)) G]
    [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ G]
    [LieGroup 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ G]
    (X : Type) [TopologicalSpace X] [CompactSpace X] [MulAction G X]
    [ContinuousSMul G X], CompactlyGeneratedSpace X → compactImagesClosed X →
    T2Space (Quotient (MulAction.orbitRel G X)) → T2Space X) := by
  sorry

end OMA.S_mo_255629
