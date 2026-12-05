import Mathlib

/-!
# Lipschitz functions in the unit ball of bounded holomorphic functions

Source: https://mathoverflow.net/questions/447614
Credit: @harryxo

The question asks whether the compact-open density theorem for holomorphic functions of
supremum norm at most one taking the value one at the first coordinate vector can be
strengthened by asking that the approximating functions be Lipschitz on the closed ball.

Formalization notes:
* `EuclideanSpace ℂ (Fin (n + 2))` has the Euclidean norm, with dimensions at least two
  indexed by `n : ℕ`. The first coordinate vector is `PiLp.single 2 0 1`.
* Functions on the open and closed balls are represented by ambient functions whose
  values outside their domains of interest play no role. Analyticity over `ℂ` on
  the open ball expresses holomorphy. Pointwise norm bounds express the supremum norm
  bound, and a Lipschitz function on the closed ball is continuous there.
* Approximation to arbitrary accuracy on every compact subset of the open ball is
  density in the compact-open topology. A finite union of compact test sets is compact.
  That topology on the unit ball of functions is second countable, so density also
  gives a countable dense family as in the quoted theorem.

`main` states the affirmative answer.
-/

namespace OMA.S_mo_447614

theorem main : ∀ (n : ℕ) (f : EuclideanSpace ℂ (Fin (n + 2)) → ℂ),
    AnalyticOnNhd ℂ f (Metric.ball 0 1) →
    (∀ z ∈ Metric.ball 0 1, ‖f z‖ ≤ 1) →
    ∀ (K : Set (EuclideanSpace ℂ (Fin (n + 2)))),
      IsCompact K → K ⊆ Metric.ball 0 1 →
      ∀ ε : ℝ, 0 < ε →
        ∃ (g : EuclideanSpace ℂ (Fin (n + 2)) → ℂ) (L : NNReal),
          AnalyticOnNhd ℂ g (Metric.ball 0 1) ∧
          LipschitzOnWith L g (Metric.closedBall 0 1) ∧
          (∀ z ∈ Metric.closedBall 0 1, ‖g z‖ ≤ 1) ∧
          g (PiLp.single 2 0 1) = 1 ∧
          ∀ z ∈ K, ‖g z - f z‖ < ε := by
  sorry

end OMA.S_mo_447614
