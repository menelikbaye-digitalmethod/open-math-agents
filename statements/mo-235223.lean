import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Precise estimate for probability an `n`-point set has diameter smaller than `1`

Source: https://mathoverflow.net/questions/235223
Credit: @yhay81

For `n` random points `x_1, ..., x_n`, uniform and independent in the unit ball of `ℝ^d`, the
question asks for the probability that they form a set of diameter at most `1`, through the ratio

  `f(n) = |{(x_1, ..., x_n) ∈ (ℝ^d)^n : |x_i| < 1, |x_i - x_j| < 1}| / |{x ∈ ℝ^d : |x| < 1/2}|^n`

(with the denominator corrected to radius `1/2` in the comments). The question states a lower
bound: the points always form a set of diameter at most `1` when they all lie in the ball of
radius `1/2` about the origin, so the probability is at least `1/2^(nd)`.

That lower bound is stated here, in both forms: the numerator of `f(n)` is at least the
denominator (that is, `f(n) ≥ 1`), and the numerator is at least `(1/2)^(nd)` times
`|unit ball|^n` (that is, the probability is at least `1/2^(nd)`). Volumes are Lebesgue measure
on `(Fin n → EuclideanSpace ℝ (Fin d))` and on `EuclideanSpace ℝ (Fin d)`, as values in `ℝ≥0∞`.

Not stated here: the asymptotics of `f(n)` asked for, and the bounds `e^{O(n^{d/(d+1)})}` and
`≳ n^d` that the question mentions without proof.
-/

namespace OMA.S_mo_235223

open MeasureTheory

/-- The configurations of `n` points of the open unit ball of `ℝ^d` with all pairwise distances
less than `1`. -/
def config (n d : ℕ) : Set (Fin n → EuclideanSpace ℝ (Fin d)) :=
  {x | (∀ i, ‖x i‖ < 1) ∧ ∀ i j, ‖x i - x j‖ < 1}

/-- The lower bound stated in the question: `f(n) ≥ 1`, and the probability is at least
`1/2^(nd)`. -/
theorem main :
    ∀ n d : ℕ,
      volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (1 / 2)) ^ n ≤ volume (config n d) ∧
        (1 / 2 : ENNReal) ^ (n * d) * volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) ^ n ≤
          volume (config n d) := by
  sorry

end OMA.S_mo_235223
