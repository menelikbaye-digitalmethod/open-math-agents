import Mathlib

/-!
# Uniform approximation of a continuous flow by a C¹ flow

Source: https://mathoverflow.net/questions/239470
Credit: @matteson

The explicit question is read affirmatively: every continuous flow on a compact
smooth manifold can be uniformly approximated on [0,1] × M by a jointly C¹ flow.
The source also asks whether C∞ approximation is possible; `main` states its
explicit C¹ question.

The source uses the distance of a Riemannian metric. We use an arbitrary metric
inducing the manifold topology, an equivalent formulation: on a compact
manifold any two compatible metrics are uniformly equivalent, so the density
assertion is independent of that choice. The pointwise strict bound below is
equivalent to the source's supremum bound, since the distance between the two
flows is continuous and [0,1] × M is compact. No restriction on dimension,
connectedness, fixed points, or recurrence is imposed.

`Flow ℝ M` includes joint continuity, the flow law, and the identity at time zero.
Its negative-time maps are the inverses of its positive-time maps, so each time
map is a homeomorphism as required by the source.
-/

open scoped Manifold ContDiff

namespace OMA.S_mo_239470

theorem main : ∀ (n : ℕ) (M : Type*) [MetricSpace M] [CompactSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    (Φ : Flow ℝ M) (ε : ℝ), 0 < ε →
    ∃ Ψ : Flow ℝ M,
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 n)) (𝓡 n) 1
        (fun p : ℝ × M => Ψ p.1 p.2) ∧
      ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x : M, dist (Φ t x) (Ψ t x) < ε := by
  sorry

end OMA.S_mo_239470
