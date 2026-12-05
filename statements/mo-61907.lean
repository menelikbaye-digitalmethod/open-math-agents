import Mathlib

/-!
# Do ninja segments exist?

Source: https://mathoverflow.net/questions/61907
Credit: @petepp2

Let `f : M → M` be a homeomorphism of a compact topological manifold. Is there a system with a
topological segment `C ⊆ M` with the following property: for every connected set `A ⊆ M` and
every `ε > 0` there is `n` with `d_H(fⁿ(C), A) < ε`, where `d_H` is the Hausdorff distance for
a fixed metric on `M`? (The poser can build such zero-dimensional sets, but not connected ones.)

Formalization:
- `M` is a compact metric space with charts modelled on `ℝ^d`.
- A topological segment is the image of a topological embedding of `[0, 1]`.
- `A` ranges over nonempty connected sets; the Hausdorff distance to the empty set is
  degenerate, so `∅` is excluded.

We state that such a system exists.
-/

namespace OMA.S_mo_61907

/-- MathOverflow 61907: some homeomorphism of a compact manifold has a ninja segment. -/
theorem main : ∃ (d : ℕ) (M : Type) (_ : MetricSpace M) (_ : CompactSpace M)
    (_ : ChartedSpace (EuclideanSpace ℝ (Fin d)) M) (f : M ≃ₜ M) (γ : unitInterval → M),
    Topology.IsEmbedding γ ∧ ∀ A : Set M, A.Nonempty → IsConnected A → ∀ ε : ℝ, 0 < ε →
      ∃ n : ℕ, Metric.hausdorffDist (f^[n] '' Set.range γ) A < ε := by
  sorry

end OMA.S_mo_61907
