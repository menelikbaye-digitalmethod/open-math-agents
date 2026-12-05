import Mathlib

/-!
# Can the spines on a spiny ball avoid sticking straight out?

Source: https://mathoverflow.net/questions/500006
Credit: @yhay81

A sea urchin attaches to every point `p` of the unit sphere in `ℝ³` one straight unit interval
(a spine) with one endpoint at `p`, otherwise disjoint from the unit sphere, and the spines of
different points are disjoint. A spine is described by its unit direction `d p`, so it is the
segment from `p` to `p + d p`. The source notes that when the directions vary continuously, some
spine points directly away from the center (`d p = p`, by the hairy ball theorem), and asks:

**Question.** Is this still true if the spines are not constrained to vary continuously?

`main` states the claim for arbitrary (not necessarily continuous) direction fields: every sea
urchin has a spine pointing straight out.

Not stated here: the source's added second question about the infimum of the volume of the union
of the spines for continuous sea urchins.
-/

namespace OMA.S_mo_500006

theorem main :
    ∀ d : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3),
      (∀ p ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, ‖d p‖ = 1) →
      (∀ p ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
        ∀ x ∈ segment ℝ p (p + d p), ‖x‖ = 1 → x = p) →
      (∀ p ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
        ∀ q ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, p ≠ q →
          Disjoint (segment ℝ p (p + d p)) (segment ℝ q (q + d q))) →
      ∃ p ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, d p = p := by
  sorry

end OMA.S_mo_500006
