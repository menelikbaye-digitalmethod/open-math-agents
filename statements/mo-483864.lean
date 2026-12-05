import Mathlib

/-!
# Maps with small fibers between manifolds of equal dimension

Source: https://mathoverflow.net/questions/483864

This is the general existence question. The domain uses half-space charts
and can have empty boundary. The target uses Euclidean charts. On a compact
domain the existence of maps with arbitrarily small fibers is independent
of the compatible metric, so a compatible metric can be used in place of
a Riemannian distance. Dimension zero cannot supply an example: the domain
would be finite, and sufficiently small fibers would force injectivity.
-/

namespace OMA.S_mo_483864

open scoped ContDiff Manifold

theorem main :
    ∃ (n : ℕ) (_ : NeZero n) (M N : Type)
      (_ : MetricSpace M) (_ : CompactSpace M)
      (_ : ChartedSpace (EuclideanHalfSpace n) M) (_ : IsManifold (𝓡∂ n) ∞ M)
      (_ : TopologicalSpace N) (_ : T2Space N) (_ : SecondCountableTopology N)
      (_ : ChartedSpace (EuclideanSpace ℝ (Fin n)) N) (_ : IsManifold (𝓡 n) ∞ N),
        (¬ ∃ f : M → N, Topology.IsEmbedding f) ∧
          ∀ ε : ℝ, 0 < ε → ∃ f : M → N,
            Continuous f ∧ ∀ y : N, Metric.diam (f ⁻¹' {y}) < ε := by
  sorry

end OMA.S_mo_483864
