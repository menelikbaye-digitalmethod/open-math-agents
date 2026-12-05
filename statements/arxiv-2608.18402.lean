import Mathlib

/-!
# A ball of mass more than one half contains the center of symmetry

Source: https://arxiv.org/abs/2608.18402 (Spencer Compton, Tselil Schramm, Algorithms for adaptive
and heteroskedastic linear regression at the computational threshold; the Claim with TeX label
claim:ball-contains, used in the proof of the ball containment claim of the adaptive regression
section)

> Let P be a distribution that is centrally symmetric around β. If P( B(c,r) ) > 1/2,
> then ‖c − β‖_2 ≤ r.

What is stated: exactly this claim, in ℝ^d for every dimension d (the paper's ambient space), for
every Borel probability measure P on ℝ^d that is centrally symmetric around β, every center c and
every radius r, with B(c, r) the closed Euclidean ball. (The closed-ball version implies the
open-ball version, since the open ball is contained in the closed one.)

Conventions: ℝ^d with the Euclidean norm ‖·‖_2 is `EuclideanSpace ℝ (Fin d)`; a distribution is a
measure `P` with `IsProbabilityMeasure P`; P is centrally symmetric around β when it is invariant
under the point reflection x ↦ 2β − x, i.e. its pushforward `P.map (fun x => 2 • β - x)` is P;
B(c, r) is `Metric.closedBall c r` = {x | ‖x − c‖ ≤ r}; masses are in `ℝ≥0∞`.
-/

namespace OMA.S_arxiv_2608_18402

open MeasureTheory

theorem main :
    ∀ (d : ℕ) (P : Measure (EuclideanSpace ℝ (Fin d))), IsProbabilityMeasure P →
      ∀ (β c : EuclideanSpace ℝ (Fin d)) (r : ℝ),
        P.map (fun x => (2 : ℝ) • β - x) = P →
        P (Metric.closedBall c r) > 1 / 2 →
        ‖c - β‖ ≤ r := by
  sorry

end OMA.S_arxiv_2608_18402
