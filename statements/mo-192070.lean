import Mathlib

/-! # Sampling from a Manifold
Source: https://mathoverflow.net/questions/192070

A precise metric-information statement: if the observed geodesic data include a
constant-speed minimizing segment for every sampled pair, then its length
recovers the distance between each sampled pair. If the sample is an ε-net,
the resulting finite metric embeds isometrically in the ambient space and is
within Hausdorff distance ε of it. This applies in particular to a closed
Riemannian manifold with its intrinsic metric.
-/
namespace OMA.S_mo_192070

def Minimizing {M : Type*} [MetricSpace M] (x y : M) (L : ℝ) : Prop :=
  ∃ γ : Set.Icc (0 : ℝ) 1 → M,
    γ ⟨0, by norm_num, by norm_num⟩ = x ∧
    γ ⟨1, by norm_num, by norm_num⟩ = y ∧
    ∀ s t, dist (γ s) (γ t) = L * |(s : ℝ) - (t : ℝ)|

theorem main :
    ∀ {M : Type*} [MetricSpace M] [CompactSpace M] (S : Finset M)
      (ε : ℝ) (hε : 0 < ε) (cover : ∀ x : M, ∃ s : S, dist x s < ε)
      (L : S → S → ℝ),
      (∀ i j : S, Minimizing (i : M) (j : M) (L i j)) →
      ∃ d : MetricSpace S,
        (∀ i j : S, @dist S d.toPseudoMetricSpace.toDist i j = L i j) ∧
        Isometry (Subtype.val : S → M) ∧
        Metric.hausdorffDist (Set.range (Subtype.val : S → M)) Set.univ ≤ ε := by
  sorry

end OMA.S_mo_192070
