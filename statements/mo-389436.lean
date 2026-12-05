import Mathlib

/-!
# The variation of a BV derivative on level sets

Source: https://mathoverflow.net/questions/389436 (Nate River, 2021-04-05; CC BY-SA).
Credit: @Toolbloxindex

For the precise representative of a real-valued BV function with zero jump part, the
question is ‘is it true that
$|Du|(u^{-1}(p)) = 0$ for all $p \in \mathbb R$?’

Conventions: The dimension is a positive natural number. The domain is
`EuclideanSpace ℝ (Fin n)` with Lebesgue measure `volume`. BV means global
Lebesgue integrability and a distributional gradient represented by a `VectorMeasure`
of finite total variation. The gradient identity uses smooth compactly supported real test
functions and Mathlib's Bochner and vector measure integrals. The approximate limits use
the density of deviations in Euclidean balls as the positive radius tends to zero.
At approximate jump points the two limits in opposite half-balls are distinct.
The jump part is the restriction of the derivative to the approximate jump set, so its
vanishing is expressed by zero total variation on that set. The representative agrees
with every existing approximate limit and may take arbitrary values elsewhere.
`VectorMeasure.variation` is evaluated on the singleton preimage as an outer measure.

Not stated here: The identification of the derivative with the classical gradient in
the smooth case, the one-dimensional argument, and the slicing characterization
mentioned in the comments.
-/

namespace OMA.S_mo_389436

open Filter MeasureTheory
open scoped Topology

/-- Euclidean space with its standard real inner product in dimension `n`. -/
abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- A finite-variation vector measure represents the distributional gradient of `u`
when it satisfies integration by parts against each smooth compactly supported test function. -/
def HasFiniteWeakDerivative {n : ℕ} (u : Space n → ℝ)
    (Du : VectorMeasure (Space n) (Space n)) : Prop :=
  IsFiniteMeasure Du.variation ∧
    ∀ φ : Space n → ℝ, (ContDiff ℝ (⊤ : ENat) φ → HasCompactSupport φ →
      (∫ x, u x • gradient φ x) = -(Du.integral φ (ContinuousLinearMap.lsmul ℝ ℝ)))

/-- The function tends approximately to `a` at `x` from `s` if, for every
positive tolerance, the volume of deviations in `s` divided by the ball volume tends to zero. -/
def IsApproximateLimitOn {n : ℕ} (u : Space n → ℝ) (x : Space n)
    (s : Set (Space n)) (a : ℝ) : Prop :=
  ∀ ε : ℝ, (0 < ε →
    Tendsto (fun r : ℝ =>
      volume (Metric.ball x r ∩ s ∩ {y | ε ≤ |u y - a|}) / volume (Metric.ball x r))
      (𝓝[Set.Ioi (0 : ℝ)] 0) (𝓝 0))

/-- The points with distinct approximate limits on opposite sides of a hyperplane
through the point. -/
def approximateJumpSet {n : ℕ} (u : Space n → ℝ) : Set (Space n) :=
  {x | ∃ (ν : Space n) (a b : ℝ),
    ‖ν‖ = 1 ∧ a ≠ b ∧
      IsApproximateLimitOn u x {y | 0 < inner ℝ (y - x) ν} a ∧
      IsApproximateLimitOn u x {y | inner ℝ (y - x) ν < 0} b}

/-- A representative is precise when its value agrees with the approximate limit
at every point where that limit exists. -/
def IsPreciseRepresentative {n : ℕ} (u : Space n → ℝ) : Prop :=
  ∀ (x : Space n) (a : ℝ), (IsApproximateLimitOn u x Set.univ a → u x = a)

theorem main :
    ∀ n : ℕ, (0 < n → ∀ (u : Space n → ℝ) (Du : VectorMeasure (Space n) (Space n)),
      (Integrable u volume →
        HasFiniteWeakDerivative u Du →
        Du.variation (approximateJumpSet u) = 0 →
        IsPreciseRepresentative u →
        ∀ p : ℝ, Du.variation (u ⁻¹' {p}) = 0)) := by sorry

end OMA.S_mo_389436
