import Mathlib

/-!
# Does approximately Fréchet differentiable imply approximately Gateaux differentiable?

Source: https://mathoverflow.net/questions/430519
Credit: @Aryan-Poonacha

The question defines, for a measurable f : ℝ^n → ℝ^m and a point p (μ is Lebesgue measure):
- f is approximately Fréchet differentiable at p if there is a linear map L such that for all
  ε > 0 the ratio μ^n({x ∈ B_r(p) : |f(x) - f(p) - L(x - p)| / |x - p| > ε}) / μ^n(B_r(p)) tends to
  0 as r → 0+;
- f is approximately Gateaux differentiable at p if for all unit vectors u there is L_u in ℝ^m such
  that for all ε > 0 the ratio μ^1({t ∈ (-r, r) : |(f(p + tu) - f(p)) / t - L_u| > ε}) / (2r) tends
  to 0 as r → 0+.
It notes that the implication fails at a single point, and asks:

  Now my question is, what if we have everywhere approximately differentiable and not just
  pointwise? Specifically, if f is everywhere approximately Fréchet differentiable, is f
  necessarily approximately Gateaux differentiable?

A comment of the asker fixes the reading: approximately Fréchet differentiable everywhere on the
domain implies approximately Gateaux differentiable everywhere on the domain.

Answer stated: no. The statement is the negation of that implication, for all n, m and f as asked.

How the question is encoded:
- ℝ^n is `EuclideanSpace ℝ (Fin n)` with Lebesgue measure `volume`; |·| is the Euclidean norm.
- `approxFrechetAt f p` and `approxGateauxAt f p` are the two definitions above. Measures are
  turned into real numbers with `ENNReal.toReal`; all sets involved have finite measure.
- Lean's division by zero is 0, so the point x = p (and t = 0) is never in the exceptional set;
  a single point has measure 0, so this does not change the ratios.

There are no asks left out.

The question had no accepted answer when read (2026-11-29 UTC). It has one posted answer, which
proves a weaker statement (a function that is approximately Fréchet differentiable almost
everywhere and approximately Gateaux differentiable only on a null set) and says that it does not
strictly answer the question. The answer and the proof given for this statement are this
submission's own, not taken from the source.
-/

namespace OMA.S_mo_430519

open Filter MeasureTheory
open scoped Topology

/-- `f` is approximately Fréchet differentiable at `p`: there is a linear map `L` such that, for
every `ε > 0`, the proportion of the ball `B_r(p)` where `|f x - f p - L (x - p)| / |x - p| > ε`
tends to `0` as `r → 0+`. -/
def approxFrechetAt {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (p : EuclideanSpace ℝ (Fin n)) : Prop :=
  ∃ L : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin m),
    ∀ ε : ℝ, 0 < ε →
      Tendsto (fun r : ℝ =>
        (volume {x ∈ Metric.ball p r | ε < ‖f x - f p - L (x - p)‖ / ‖x - p‖}).toReal /
          (volume (Metric.ball p r)).toReal)
        (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ))

/-- `f` is approximately Gateaux differentiable at `p`: for every unit vector `u` there is `v`
such that, for every `ε > 0`, the proportion of the interval `(-r, r)` where
`|(f (p + t u) - f p) / t - v| > ε` tends to `0` as `r → 0+`. -/
def approxGateauxAt {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (p : EuclideanSpace ℝ (Fin n)) : Prop :=
  ∀ u : EuclideanSpace ℝ (Fin n), ‖u‖ = 1 →
    ∃ v : EuclideanSpace ℝ (Fin m), ∀ ε : ℝ, 0 < ε →
      Tendsto (fun r : ℝ =>
        (volume {t ∈ Set.Ioo (-r) r | ε < ‖t⁻¹ • (f (p + t • u) - f p) - v‖}).toReal /
          (2 * r))
        (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ))

theorem main : ¬ (∀ (n m : ℕ) (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)),
    Measurable f → (∀ p, approxFrechetAt f p) → (∀ p, approxGateauxAt f p)) := by
  sorry

end OMA.S_mo_430519
