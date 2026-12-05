import Mathlib

/-!
# Triple-radius covering in a Vitali layering

Sabine Braun and Roman Sauer, *Volume and macroscopic scalar curvature*, Lemma 7.1(2).
https://arxiv.org/abs/2012.08999

The union of a layer and all later layers is contained in the union of the balls
in that layer dilated by a factor of three. The inclusion uses only the metric
and the Vitali layering axioms, so it is stated for a general metric space.
-/

namespace OMA.S_arxiv_2012_08999

open Set Metric

/-- A layer assignment indexes each ball in exactly one of the finitely many layers. -/
def IsVitaliLayering {X J : Type*} [MetricSpace X] {n : ℕ}
    (center : J → X) (radius : J → ℝ) (layer : J → Fin n) : Prop :=
  (∀ j k, j ≠ k → layer j = layer k →
    Disjoint (ball (center j) (radius j)) (ball (center k) (radius k))) ∧
  (∀ i j, i < layer j → ∃ k, layer k = i ∧ radius j ≤ radius k ∧
    (ball (center j) (radius j) ∩ ball (center k) (radius k)).Nonempty)

theorem main : ∀ {X J : Type*} [MetricSpace X] {n : ℕ}
    (center : J → X) (radius : J → ℝ) (layer : J → Fin n)
    (_cover : (⋃ j, ball (center j) (radius j)) = univ)
    (h : IsVitaliLayering center radius layer) (i : Fin n),
    (⋃ j, ⋃ (_ : i ≤ layer j), ball (center j) (radius j)) ⊆
      ⋃ k, ⋃ (_ : layer k = i), ball (center k) (3 * radius k) := by
  sorry

end OMA.S_arxiv_2012_08999
