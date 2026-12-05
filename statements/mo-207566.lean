import Mathlib

/-!
# Simultaneous approximation in a Hölder space and in L²(μ) of a function and its derivative

Source: https://mathoverflow.net/questions/207566
Credit: Sudharsan Rajendiran

Let μ be a probability measure on the circle S¹ = ℝ/ℤ which is singular with respect to Lebesgue
measure, and 0 < β < 1. Say that a pair (f, g) with f ∈ L²(μ) and g in the β-Hölder space has
property (*) if there are smooth functions φₙ on the circle with φₙ' → f in L²(μ) and φₙ → g in the
β-Hölder norm. The asker expects (I think that ...) that, e.g., all pairs (f, g) in which g is
α-Hölder for some α > β have property (*). We state this expected claim.

Formalisation conventions: functions on the circle are 1-periodic functions ℝ → ℝ and μ is a
probability measure on ℝ concentrated on [0, 1) (a fundamental domain), singular with respect to
Lebesgue measure. Convergence in the β-Hölder norm of the periodic functions hₙ = φₙ - g is written
out explicitly: for every ε > 0, eventually |hₙ x| ≤ ε and |hₙ x - hₙ y| ≤ ε |x - y|^β for all
real x, y (for 1-periodic functions this is equivalent to using the circle distance). Convergence
in L²(μ) is ∫ |φₙ' - f|² dμ → 0 (as an extended nonnegative lower integral). The exponents satisfy
0 < β < α ≤ 1.
-/

namespace OMA.S_mo_207566

open MeasureTheory Filter Topology
open scoped ContDiff

/-- A real function is 1-periodic. -/
def IsPeriodic1 (h : ℝ → ℝ) : Prop := ∀ x : ℝ, h (x + 1) = h x

/-- The function g is α-Hölder with some constant. -/
def IsHolder (α : ℝ) (g : ℝ → ℝ) : Prop :=
  ∃ C : ℝ, ∀ x y : ℝ, |g x - g y| ≤ C * |x - y| ^ α

/-- Property (*): smooth 1-periodic φₙ with φₙ' → f in L²(μ) and φₙ → g in the β-Hölder norm. -/
def PropStar (μ : Measure ℝ) (β : ℝ) (f g : ℝ → ℝ) : Prop :=
  ∃ φ : ℕ → ℝ → ℝ, (∀ n, ContDiff ℝ ∞ (φ n) ∧ IsPeriodic1 (φ n)) ∧
    Tendsto (fun n => ∫⁻ x, ‖deriv (φ n) x - f x‖ₑ ^ (2 : ℝ) ∂μ) atTop (𝓝 0) ∧
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ x y : ℝ,
      |φ n x - g x| ≤ ε ∧
        |(φ n x - g x) - (φ n y - g y)| ≤ ε * |x - y| ^ β

theorem main :
    ∀ (μ : Measure ℝ) [IsProbabilityMeasure μ], μ (Set.Ico 0 1)ᶜ = 0 → μ ⟂ₘ volume →
      ∀ (α β : ℝ), 0 < β → β < α → α ≤ 1 →
      ∀ (f g : ℝ → ℝ), MemLp f 2 μ → IsPeriodic1 g → IsHolder α g →
        PropStar μ β f g := by
  sorry

end OMA.S_mo_207566
