import Mathlib

/-!
# Local dimension of the stationary measure for an interval system with a fold

Matheus Manzatto, MathOverflow question 454667 (CC BY-SA 4.0).
https://mathoverflow.net/questions/454667
Lean statement by @Abomination81.
-/

namespace OMA.S_mo_454667

open Filter Set MeasureTheory
open scoped Topology

/-- The third interval map is represented by a measurable extension to the real line.
Only its restriction to the unit interval enters the stationary law. At the endpoints
of the left half, the derivative is taken from within that half. -/
def IsFoldingMap (f : ℝ → ℝ) : Prop :=
  Measurable f ∧ MapsTo f (Icc 0 1) (Icc 0 1) ∧
  ContDiffOn ℝ 2 f (Icc 0 (1 / 2)) ∧ f 0 = 0 ∧ f (1 / 2) = 1 ∧
  ∀ x ∈ Icc 0 (1 / 2), 1 < derivWithin f (Icc 0 (1 / 2)) x ∧ f x = f (1 - x)

/-- The first two maps append a fair binary digit. The third map has weight 1 - p. -/
def IsStationary (f : ℝ → ℝ) (p : ℝ) (μ : Measure ℝ) : Prop :=
  μ (Icc (0 : ℝ) 1)ᶜ = 0 ∧
  μ = ENNReal.ofReal (p / 2) • μ.map (fun x : ℝ ↦ x / 2) +
      ENNReal.ofReal (p / 2) • μ.map (fun x : ℝ ↦ (1 + x) / 2) +
      ENNReal.ofReal (1 - p) • μ.map f

/-- For small positive folding probability the source describes a unique stationary
probability measure. The main question asks whether its lower and upper local
dimensions agree almost everywhere at the same positive constant. A positive
almost-everywhere lower bound is the weaker alternative asked in the source. -/
theorem main :
    ∀ f : ℝ → ℝ, IsFoldingMap f →
      ∃ ε : ℝ, 0 < ε ∧ ∀ p ∈ Icc (0 : ℝ) 1, 0 < 1 - p → 1 - p < ε →
        ∀ (μ : Measure ℝ) [IsProbabilityMeasure μ], IsStationary f p μ →
          ∃ d : ℝ, 0 < d ∧ ∀ᵐ x ∂μ,
            Tendsto (fun r : ℝ ↦ Real.log (μ.real (Metric.ball x r)) / Real.log r)
              (𝓝[>] 0) (𝓝 d) := by
  sorry

end OMA.S_mo_454667
