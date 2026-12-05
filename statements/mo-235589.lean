import Mathlib

/-!
# Open (resp., closed) balls homeomorphic to open (resp., closed) discs on the plane

Source: https://mathoverflow.net/questions/235589 (Clem., CC BY-SA 3.0).
Credit: @jeremyfo

The source: let `Σ` be a compact (smooth) surface, with a geodesic metric `d` (compatible with
the topology of `Σ`). Let `x ∈ Σ`, and suppose you have the following: for every `r < 1`, the
open balls `B(x,r) = {y ∈ Σ, d(x,y) < r}` are homeomorphic to an open disc on the plane. Then,
is the following true: for every `r < 1`, the closed balls
`B̄(x,r) = {y ∈ Σ, d(x,y) ≤ r}` are homeomorphic to a closed disk on the plane?

`main` states the positive answer. A counterexample is a proof of the negation of `main`.

Reading choices, where the source leaves something implicit:
* A compact surface is a compact metrizable space locally homeomorphic to the plane (without
  boundary). The metric `d` is arbitrary, so the smooth structure plays no role beyond the
  topology, and `Σ` is given as a compact metric space with an atlas modelled on `ℝ²`.
* The metric is geodesic: any two points `p`, `q` are joined by a path `γ` parametrised by
  `[0, d(p,q)]` with `d(γ(s), γ(t)) = |s - t|`.
* The radii are positive: `0 < r < 1` (for `r ≤ 0` the open ball is empty).
* The open disc and the closed disk are the open and closed unit balls of the Euclidean
  plane.

Status, from the comments under the source (not part of the statement): a comment by Moishe
Kohan says that this is true; no proof was posted.
-/

namespace OMA.S_mo_235589

universe u

/-- The metric of `X` is geodesic: any two points are joined by a path that is isometric on
the interval `[0, dist p q]`. -/
def IsGeodesicMetric (X : Type u) [MetricSpace X] : Prop :=
  ∀ p q : X, ∃ γ : ℝ → X, γ 0 = p ∧ γ (dist p q) = q ∧
    ∀ s ∈ Set.Icc (0 : ℝ) (dist p q), ∀ t ∈ Set.Icc (0 : ℝ) (dist p q),
      dist (γ s) (γ t) = |s - t|

theorem main :
    ∀ (S : Type u) [MetricSpace S] [CompactSpace S]
      [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] (x : S),
      IsGeodesicMetric S →
      (∀ r : ℝ, 0 < r → r < 1 →
        Nonempty (Metric.ball x r ≃ₜ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1)) →
      ∀ r : ℝ, 0 < r → r < 1 →
        Nonempty (Metric.closedBall x r ≃ₜ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) := by
  sorry

end OMA.S_mo_235589
