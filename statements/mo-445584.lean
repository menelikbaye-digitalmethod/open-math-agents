import Mathlib

/-!
# Local integrability of `f ^ (-a)` near a nondegenerate minimum

Source: https://mathoverflow.net/questions/445584

The post: let `0 < a < d/2`, let `B` be the unit ball of `ℝ^d` centered at the origin, and let
`f : B → [0, ∞)` be a smooth function such that
(1) `f(x) ≥ f(0)`, (2) `∇f(x) ≠ 0` for all `x ≠ 0`, (3) the Hessian `D²f(0)` is positive definite.
The title asks: is `f^{-a}` locally integrable?

Reading choices:
* `ℝ^d` is `EuclideanSpace ℝ (Fin d)` with Lebesgue measure `volume`; `B` is the open unit ball
  `Metric.ball 0 1`. `f` is a function on the whole space that is only constrained on `B`:
  it is smooth there (`ContDiffOn ℝ ∞ f B`, and `B` is open) and nonnegative there.
* (2) is stated with the Fréchet derivative: `fderiv ℝ f x ≠ 0` (equivalent to a nonzero gradient).
* (3) is stated with the second Fréchet derivative: `fderiv ℝ (fderiv ℝ f) 0 v v > 0` for all
  `v ≠ 0`, i.e. `vᵀ D²f(0) v > 0`.
* The conclusion follows the title: `f ^ (-a)` is locally integrable on `B`, that is, integrable
  on a neighbourhood (within `B`) of every point of `B`; equivalently, on every compact subset
  of `B`. The body of the post writes integrable on `B`, but `f` is only given on the open ball,
  so the hypotheses give no control of `f` near the boundary sphere; the local form is the one
  stated here.
* `f x ^ (-a)` is the real power `Real.rpow`. If `f 0 = 0`, Lean evaluates `0 ^ (-a)` to `0`
  rather than `+∞`; this concerns the single point `0`, which is Lebesgue-null because the
  hypothesis `0 < a < d/2` forces `d ≥ 1`, so integrability is unaffected.
-/

namespace OMA.S_mo_445584

open MeasureTheory Metric
open scoped ContDiff

/-- If `f ≥ 0` is smooth on the open unit ball `B` of `ℝ^d`, has its minimum over `B` at `0`,
has no other stationary point in `B`, and has positive definite Hessian at `0`, then
`f ^ (-a)` is locally integrable on `B` for `0 < a < d/2`. -/
theorem main : ∀ (d : ℕ) (a : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ),
    0 < a → a < d / 2 →
    ContDiffOn ℝ ∞ f (ball 0 1) →
    (∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin d)) 1, 0 ≤ f x) →
    (∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin d)) 1, f 0 ≤ f x) →
    (∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin d)) 1, x ≠ 0 → fderiv ℝ f x ≠ 0) →
    (∀ v : EuclideanSpace ℝ (Fin d), v ≠ 0 → 0 < fderiv ℝ (fderiv ℝ f) 0 v v) →
    LocallyIntegrableOn (fun x => f x ^ (-a)) (ball 0 1) volume := by
  sorry

end OMA.S_mo_445584
