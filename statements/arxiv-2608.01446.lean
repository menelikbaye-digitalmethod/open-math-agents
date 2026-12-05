import Mathlib

/-!
# Uniform local embedding radius for a covering over a compact set

Irene Silvestre-Roselló and Vukašin Stojisavljević,
*Coarse nodal counts on sub-Riemannian manifolds*, Lemma 6.1.
https://arxiv.org/abs/2608.01446

Every sufficiently small open ball centered in the compact set embeds under the
quotient projection. We state the metric-covering form of the lemma, where the
domain metric specializes to the Carnot–Carathéodory metric and the covering
specializes to the quotient by the lattice.
-/

namespace OMA.S_arxiv_2608_01446

theorem main : ∀ (G N : Type*) [MetricSpace G] [TopologicalSpace N]
    (π : G → N), IsCoveringMap π → ∀ (K : Set G), IsCompact K →
    ∃ r₀ > (0 : ℝ), ∀ g ∈ K, ∀ r < r₀,
      Topology.IsEmbedding ((Metric.ball g r).domRestrict π) := by
  sorry

end OMA.S_arxiv_2608_01446
