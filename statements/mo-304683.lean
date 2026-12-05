import Mathlib

namespace OMA.S_mo_304683

/--
# Theoretical justification of time-series forecasting using Takens' embedding

Source: https://mathoverflow.net/questions/304683

If the delay-coordinate map is an embedding, the exact one-step forecast is a
continuous function on the set of realizable delay vectors. This general form
applies in particular to the stated Takens delay embedding, with V = ℝ and
W = (Fin (2 * m + 1) → ℝ). Compactness and smoothness are not needed beyond
continuity and the assumed embedding. No claim is made that arbitrary
continuous observations satisfy the embedding hypothesis.
-/
theorem main : ∀ (M : Type) (V : Type) (W : Type)
    [TopologicalSpace M] [TopologicalSpace V] [TopologicalSpace W]
    (f : M → M) (φ : M → V) (Φ : M → W),
    Continuous f → Continuous φ → Topology.IsEmbedding Φ →
    ∃ g : Set.range Φ → V,
      Continuous g ∧ ∀ x : M, g ⟨Φ x, ⟨x, rfl⟩⟩ = φ (f x) := by
  sorry

end OMA.S_mo_304683
