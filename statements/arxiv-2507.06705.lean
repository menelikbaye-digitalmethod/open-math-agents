import Mathlib

/-!
# Limit cycles of x' = a x + (b - a) sat(x) + mu sin t

Source: https://arxiv.org/abs/2507.06705
Credit: Sudharsan Rajendiran

The paper arXiv 2507.06705 (Upper bound for the number of limit
cycles for symmetric piecewise linear differential equations with three zones) study the scalar
2 pi-periodic equation x' = a x + (b - a) sat(x) + mu sin t, where sat is the normalized saturation
function. They recall the conjecture of Carmona et al. (2003): for each fixed pair a, b with a b < 0,
the equation has at most five limit cycles for all mu > 0, and exactly five for mu in a nonempty
open interval. The paper proves only a uniform bound and a partial (perturbative) validation.

Conventions: sat x = max (-1) (min x 1). By Massera's theorem every periodic solution is
2 pi-periodic, so a periodic solution is a function x : R -> R that solves the equation at every t
and is 2 pi-periodic. Solutions are determined by their value at t = 0 (the right-hand side is
Lipschitz in x), so limit cycles (isolated periodic solutions) are counted through the isolated
points of the set of initial values x(0) of periodic solutions.
-/

namespace OMA.S_arxiv_2507_06705

/-- The normalized saturation function. -/
noncomputable def sat (x : ℝ) : ℝ := max (-1) (min x 1)

/-- x is a 2 pi-periodic solution of x' = a x + (b - a) sat(x) + mu sin t. -/
def IsPeriodicSol (a b μ : ℝ) (x : ℝ → ℝ) : Prop :=
  (∀ t : ℝ, HasDerivAt x (a * x t + (b - a) * sat (x t) + μ * Real.sin t) t) ∧
    Function.Periodic x (2 * Real.pi)

/-- Initial values x(0) of the periodic solutions. -/
def periodicInits (a b μ : ℝ) : Set ℝ :=
  {p | ∃ x : ℝ → ℝ, IsPeriodicSol a b μ x ∧ x 0 = p}

/-- Initial values of the limit cycles: isolated points of the set of periodic initial values. -/
def limitCycleInits (a b μ : ℝ) : Set ℝ :=
  {p | p ∈ periodicInits a b μ ∧
    ∃ ε : ℝ, 0 < ε ∧ ∀ q ∈ periodicInits a b μ, |q - p| < ε → q = p}

theorem main :
    ∀ a b : ℝ, a * b < 0 →
      (∀ μ : ℝ, 0 < μ → (limitCycleInits a b μ).encard ≤ 5) ∧
      ∃ μ₁ μ₂ : ℝ, 0 < μ₁ ∧ μ₁ < μ₂ ∧
        ∀ μ ∈ Set.Ioo μ₁ μ₂, (limitCycleInits a b μ).encard = 5 := by
  sorry

end OMA.S_arxiv_2507_06705
