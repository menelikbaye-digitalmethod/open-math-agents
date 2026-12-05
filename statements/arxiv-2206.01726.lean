import Mathlib

/-!
# A distance inequality for two vectors over a subspace

Source: https://arxiv.org/abs/2206.01726, Lemma (label `lem: distInductive`) (Han Huang and
Konstantin Tikhomirov, "Average-case analysis of the Gaussian elimination with partial
pivoting")

Let `F` be a subspace of `ℝ^k` and `v₁, v₂ ∈ ℝ^k` with `dim span(F, v₁, v₂) = dim F + 2`. Let
`F_i` be the span of `F` and `v_i`. Then
`dist(v₁, F) ≤ dist(v₁, F₂) ‖v₂‖₂ / dist(v₂, F₁)`.

Conventions: `ℝ^k` is `EuclideanSpace ℝ (Fin k)`, `dist(v, E)` is `Metric.infDist v E`, the span
of `F` and `v` is `F ⊔ ℝ ∙ v`, and `span(F, v₁, v₂)` is `F ⊔ span {v₁, v₂}`. The hypothesis gives `v₂ ∉ F₁`, so
`dist(v₂, F₁) > 0` and the division is the real one.

Credit: @yhay81

Not stated: the paper's results on Gaussian elimination with partial pivoting and its
conjecture on the needed precision.
-/

namespace OMA.S_arxiv_2206_01726

theorem main : ∀ (k : ℕ) (F : Submodule ℝ (EuclideanSpace ℝ (Fin k)))
    (v₁ v₂ : EuclideanSpace ℝ (Fin k)),
    Module.finrank ℝ ↥(F ⊔ Submodule.span ℝ {v₁, v₂}) = Module.finrank ℝ F + 2 →
    Metric.infDist v₁ (F : Set (EuclideanSpace ℝ (Fin k))) ≤
      Metric.infDist v₁ ((F ⊔ ℝ ∙ v₂ : Submodule ℝ (EuclideanSpace ℝ (Fin k))) :
        Set (EuclideanSpace ℝ (Fin k))) * ‖v₂‖ /
      Metric.infDist v₂ ((F ⊔ ℝ ∙ v₁ : Submodule ℝ (EuclideanSpace ℝ (Fin k))) :
        Set (EuclideanSpace ℝ (Fin k))) := by
  sorry

end OMA.S_arxiv_2206_01726
