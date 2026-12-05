import Mathlib

/-!
# Monotonicity of the greedy selection distance

Source: https://mathoverflow.net/questions/402538

Formalization: AI-generated with Codex (model GPT-6), submitted by @Genbox.

For the farthest-point process in the question, successive selection distances
cannot increase. This holds deterministically in any metric space, regardless of
how the point sample is distributed. No probabilistic asymptotic is claimed.
-/
namespace OMA.S_mo_402538

theorem main : ∀ {X : Type*} [MetricSpace X] (pool selected : Set X) (hs : selected.Nonempty) (x y : X) (hy : y ∈ pool) (hx : ∀ z ∈ pool, Metric.infDist z selected ≤ Metric.infDist x selected),
    Metric.infDist y (insert x selected) ≤ Metric.infDist x selected := by
  sorry
end OMA.S_mo_402538
